import Mathlib.Data.Rat.Init
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.SProd
import Mathlib.Data.Semiquot
import Mathlib.Algebra.Homology.SpectralObject.HasSpectralSequence
import Mathlib.Algebra.Quotient
import Mathlib.Data.Bracket
import Mathlib.Algebra.Notation
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.Complex.Order
import Mathlib.Basic.NNReal.Basic
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.RingTheory.DividedPowers.Basic
import Mathlib.RingTheory.WittVector.Defs
import Mathlib.CategoryTheory.CopyDiscardCategory.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.Basic.Unique
import Mathlib.Algebra.Homology.Embedding.Basic
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Algebra.Group.Invertible.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Semigroup
import Mathlib.Algebra.Notation.Defs
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Pairing
import Mathlib.Data.FinEnum
import Mathlib.SetTheory.ZFC.PSet
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.Algebra.Order.Sub.WithTop
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Algebra.Group.Hom.CompTypeclasses
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Topology.Algebra.Module.Multilinear.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.RingTheory.LocalRing.Pullback
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.FunLike.Group
import Mathlib.Data.Sum.Interval
import Mathlib.Topology.Algebra.Module.Alternating.Topology
import Mathlib.Topology.ContinuousMap.LocallyConstant
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Module.Submodule.Bilinear
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.LinearAlgebra.FixedSubmodule
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Group.Graph
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Bilinear
import Leanify.Library.TypesModel
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Path
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne

namespace Leanify.Types
variable {α : Type}
section
open CategoryTheory
structure AdjointSubfieldData where
  A : Type
  B : Type
  [a : Field A]
  [b : Field B]
  f : A →+* B
  s : Subfield A
  t : Subfield B
/-- Subfield image comparison. -/
noncomputable abbrev AdjointSubfieldInput : Type 1 :=
  AdjointSubfieldData
noncomputable abbrev AdjointSubfieldLaw (x : AdjointSubfieldInput) : Prop := letI := x.a; letI := x.b; Subfield.map x.f x.s ≤ x.t ↔ x.s ≤ Subfield.comap x.f x.t
end
section
open CategoryTheory
structure AdjointSubalgebraData where
  R : Type
  [r : CommRing R]
  A : Type
  B : Type
  [a : Ring A]
  [b : Ring B]
  [u : Algebra R A]
  [v : Algebra R B]
  f : A →ₐ[R] B
  s : Subalgebra R A
  t : Subalgebra R B
/-- Subalgebra image comparison. -/
noncomputable abbrev AdjointSubalgebraInput : Type 1 :=
  AdjointSubalgebraData
noncomputable abbrev AdjointSubalgebraLaw (x : AdjointSubalgebraInput) : Prop := letI := x.r; letI := x.a; letI := x.b; letI := x.u; letI := x.v; Subalgebra.map x.f x.s ≤ x.t ↔ x.s ≤ Subalgebra.comap x.f x.t
end
section
open CategoryTheory
structure AdjointIntermediateFieldData where
  R : Type
  [r : Field R]
  A : Type
  B : Type
  [a : Field A]
  [b : Field B]
  [u : Algebra R A]
  [v : Algebra R B]
  f : A →ₐ[R] B
  s : IntermediateField R A
  t : IntermediateField R B
/-- Intermediate field image comparison. -/
noncomputable abbrev AdjointIntermediateFieldInput : Type 1 :=
  AdjointIntermediateFieldData
noncomputable abbrev AdjointIntermediateFieldLaw (x : AdjointIntermediateFieldInput) : Prop := letI := x.r; letI := x.a; letI := x.b; letI := x.u; letI := x.v; IntermediateField.map x.f x.s ≤ x.t ↔ x.s ≤ IntermediateField.comap x.f x.t
end
section
open CategoryTheory
structure AdjointLieIdealData where
  R : Type
  [r : CommRing R]
  A : Type
  B : Type
  [a : LieRing A]
  [b : LieRing B]
  [u : LieAlgebra R A]
  [v : LieAlgebra R B]
  f : A →ₗ⁅R⁆ B
  s : LieIdeal R A
  t : LieIdeal R B
/-- Lie ideal image comparison. -/
noncomputable abbrev AdjointLieIdealInput : Type 1 :=
  AdjointLieIdealData
noncomputable abbrev AdjointLieIdealLaw (x : AdjointLieIdealInput) : Prop := letI := x.r; letI := x.a; letI := x.b; letI := x.u; letI := x.v; LieIdeal.map x.f x.s ≤ x.t ↔ x.s ≤ LieIdeal.comap x.f x.t
end
section
open CategoryTheory
structure AdjointLieSubalgebraData where
  R : Type
  [r : CommRing R]
  A : Type
  B : Type
  [a : LieRing A]
  [b : LieRing B]
  [u : LieAlgebra R A]
  [v : LieAlgebra R B]
  f : A →ₗ⁅R⁆ B
  s : LieSubalgebra R A
  t : LieSubalgebra R B
/-- Lie subalgebra image comparison. -/
noncomputable abbrev AdjointLieSubalgebraInput : Type 1 :=
  AdjointLieSubalgebraData
noncomputable abbrev AdjointLieSubalgebraLaw (x : AdjointLieSubalgebraInput) : Prop := letI := x.r; letI := x.a; letI := x.b; letI := x.u; letI := x.v; LieSubalgebra.map x.f x.s ≤ x.t ↔ x.s ≤ LieSubalgebra.comap x.f x.t
end
section
open CategoryTheory
structure AdjointNonUnitalSubalgebraData where
  R : Type
  [r : CommRing R]
  A : Type
  B : Type
  [a : Ring A]
  [b : Ring B]
  [u : Algebra R A]
  [v : Algebra R B]
  f : A →ₙₐ[R] B
  s : NonUnitalSubalgebra R A
  t : NonUnitalSubalgebra R B
/-- Nonunital subalgebra image comparison. -/
noncomputable abbrev AdjointNonUnitalSubalgebraInput : Type 1 :=
  AdjointNonUnitalSubalgebraData
noncomputable abbrev AdjointNonUnitalSubalgebraLaw (x : AdjointNonUnitalSubalgebraInput) : Prop := letI := x.r; letI := x.a; letI := x.b; letI := x.u; letI := x.v; NonUnitalSubalgebra.map x.f x.s ≤ x.t ↔ x.s ≤ NonUnitalSubalgebra.comap x.f x.t
end
section
open CategoryTheory
structure AdjointSubmonoidData where
  A : Type
  B : Type
  [a : Monoid A]
  [b : Monoid B]
  f : A →* B
  s : Submonoid A
  t : Submonoid B
/-- Submonoid image comparison. -/
noncomputable abbrev AdjointSubmonoidInput : Type 1 :=
  AdjointSubmonoidData
noncomputable abbrev AdjointSubmonoidLaw (x : AdjointSubmonoidInput) : Prop := letI := x.a; letI := x.b; Submonoid.map x.f x.s ≤ x.t ↔ x.s ≤ Submonoid.comap x.f x.t
end
section
open CategoryTheory
structure AdjointAddSubmonoidData where
  A : Type
  B : Type
  [a : AddMonoid A]
  [b : AddMonoid B]
  f : A →+ B
  s : AddSubmonoid A
  t : AddSubmonoid B
/-- Additive submonoid image comparison. -/
noncomputable abbrev AdjointAddSubmonoidInput : Type 1 :=
  AdjointAddSubmonoidData
noncomputable abbrev AdjointAddSubmonoidLaw (x : AdjointAddSubmonoidInput) : Prop := letI := x.a; letI := x.b; AddSubmonoid.map x.f x.s ≤ x.t ↔ x.s ≤ AddSubmonoid.comap x.f x.t
end
section
open CategoryTheory
structure MeetSubgroupData where
  A : Type
  [a : Group A]
  s : Subgroup A
  t : Subgroup A
/-- Subgroup intersection pair. -/
noncomputable abbrev MeetSubgroupInput : Type 1 :=
  MeetSubgroupData
/-- Subgroup intersection value. -/
noncomputable abbrev MeetSubgroupResult : Type 1 :=
  Σ x : MeetSubgroupData, letI := x.a; Subgroup x.A
noncomputable abbrev MeetSubgroupIntersection (x : MeetSubgroupInput) : MeetSubgroupResult := letI := x.a; ⟨x, Subgroup.mk (Submonoid.mk (Subsemigroup.mk ((x.s : Set x.A) ∩ (x.t : Set x.A)) (fun p q => ⟨x.s.mul_mem p.1 q.1, x.t.mul_mem p.2 q.2⟩)) ⟨x.s.one_mem, x.t.one_mem⟩) (fun p => ⟨x.s.inv_mem p.1, x.t.inv_mem p.2⟩)⟩
noncomputable abbrev MeetSubgroupInfimum (x : MeetSubgroupInput) : MeetSubgroupResult := letI := x.a; ⟨x, x.s ⊓ x.t⟩
end
section
open CategoryTheory
structure MeetAddSubgroupData where
  A : Type
  [a : AddGroup A]
  s : AddSubgroup A
  t : AddSubgroup A
/-- Additive subgroup intersection pair. -/
noncomputable abbrev MeetAddSubgroupInput : Type 1 :=
  MeetAddSubgroupData
/-- Additive subgroup intersection value. -/
noncomputable abbrev MeetAddSubgroupResult : Type 1 :=
  Σ x : MeetAddSubgroupData, letI := x.a; AddSubgroup x.A
noncomputable abbrev MeetAddSubgroupIntersection (x : MeetAddSubgroupInput) : MeetAddSubgroupResult := letI := x.a; ⟨x, AddSubgroup.mk (AddSubmonoid.mk (AddSubsemigroup.mk ((x.s : Set x.A) ∩ (x.t : Set x.A)) (fun p q => ⟨x.s.add_mem p.1 q.1, x.t.add_mem p.2 q.2⟩)) ⟨x.s.zero_mem, x.t.zero_mem⟩) (fun p => ⟨x.s.neg_mem p.1, x.t.neg_mem p.2⟩)⟩
noncomputable abbrev MeetAddSubgroupInfimum (x : MeetAddSubgroupInput) : MeetAddSubgroupResult := letI := x.a; ⟨x, x.s ⊓ x.t⟩
end
section
open CategoryTheory
structure MeetSubringData where
  A : Type
  [a : Ring A]
  s : Subring A
  t : Subring A
/-- Pair of subrings. -/
noncomputable abbrev MeetSubringInput : Type 1 :=
  MeetSubringData
/-- Subring intersection value. -/
noncomputable abbrev MeetSubringResult : Type 1 :=
  Σ x : MeetSubringData, letI := x.a; Subring x.A
noncomputable abbrev MeetSubringIntersection (x : MeetSubringInput) : MeetSubringResult := letI := x.a; ⟨x, Subring.mk (Subsemiring.mk (Submonoid.mk (Subsemigroup.mk ((x.s : Set x.A) ∩ (x.t : Set x.A)) (fun p q => ⟨x.s.mul_mem p.1 q.1, x.t.mul_mem p.2 q.2⟩)) ⟨x.s.one_mem, x.t.one_mem⟩) (fun p q => ⟨x.s.add_mem p.1 q.1, x.t.add_mem p.2 q.2⟩) ⟨x.s.zero_mem, x.t.zero_mem⟩) (fun p => ⟨x.s.neg_mem p.1, x.t.neg_mem p.2⟩)⟩
noncomputable abbrev MeetSubringInfimum (x : MeetSubringInput) : MeetSubringResult := letI := x.a; ⟨x, x.s ⊓ x.t⟩
end
section
open CategoryTheory
structure MeetSubfieldData where
  A : Type
  [a : Field A]
  s : Subfield A
  t : Subfield A
/-- Pair of subfields. -/
noncomputable abbrev MeetSubfieldInput : Type 1 :=
  MeetSubfieldData
/-- Subfield intersection value. -/
noncomputable abbrev MeetSubfieldResult : Type 1 :=
  Σ x : MeetSubfieldData, letI := x.a; Subfield x.A
noncomputable abbrev MeetSubfieldIntersection (x : MeetSubfieldInput) : MeetSubfieldResult := letI := x.a; ⟨x, Subfield.mk (Subring.mk (Subsemiring.mk (Submonoid.mk (Subsemigroup.mk ((x.s : Set x.A) ∩ (x.t : Set x.A)) (fun p q => ⟨x.s.mul_mem p.1 q.1, x.t.mul_mem p.2 q.2⟩)) ⟨x.s.one_mem, x.t.one_mem⟩) (fun p q => ⟨x.s.add_mem p.1 q.1, x.t.add_mem p.2 q.2⟩) ⟨x.s.zero_mem, x.t.zero_mem⟩) (fun p => ⟨x.s.neg_mem p.1, x.t.neg_mem p.2⟩)) (fun _ p => ⟨x.s.inv_mem p.1, x.t.inv_mem p.2⟩)⟩
noncomputable abbrev MeetSubfieldInfimum (x : MeetSubfieldInput) : MeetSubfieldResult := letI := x.a; ⟨x, x.s ⊓ x.t⟩
end
section
open CategoryTheory
structure MeetSubalgebraData where
  R : Type
  [r : CommRing R]
  A : Type
  [a : Ring A]
  [u : Algebra R A]
  s : Subalgebra R A
  t : Subalgebra R A
/-- Pair of subalgebras. -/
noncomputable abbrev MeetSubalgebraInput : Type 1 :=
  MeetSubalgebraData
/-- Subalgebra intersection value. -/
noncomputable abbrev MeetSubalgebraResult : Type 1 :=
  Σ x : MeetSubalgebraData, letI := x.a; letI := x.r; letI := x.u; Subalgebra x.R x.A
noncomputable abbrev MeetSubalgebraIntersection (x : MeetSubalgebraInput) : MeetSubalgebraResult := letI := x.a; letI := x.r; letI := x.u; ⟨x, Subalgebra.mk (Subsemiring.mk (Submonoid.mk (Subsemigroup.mk ((x.s : Set x.A) ∩ (x.t : Set x.A)) (fun p q => ⟨x.s.mul_mem p.1 q.1, x.t.mul_mem p.2 q.2⟩)) ⟨x.s.one_mem, x.t.one_mem⟩) (fun p q => ⟨x.s.add_mem p.1 q.1, x.t.add_mem p.2 q.2⟩) ⟨x.s.zero_mem, x.t.zero_mem⟩) (fun r => ⟨x.s.algebraMap_mem r, x.t.algebraMap_mem r⟩)⟩
noncomputable abbrev MeetSubalgebraInfimum (x : MeetSubalgebraInput) : MeetSubalgebraResult := letI := x.a; letI := x.r; letI := x.u; ⟨x, x.s ⊓ x.t⟩
end
section
open CategoryTheory
structure MeetIntermediateFieldData where
  R : Type
  [r : Field R]
  A : Type
  [a : Field A]
  [u : Algebra R A]
  s : IntermediateField R A
  t : IntermediateField R A
/-- Pair of intermediate fields. -/
noncomputable abbrev MeetIntermediateFieldInput : Type 1 :=
  MeetIntermediateFieldData
/-- Intermediate field intersection value. -/
noncomputable abbrev MeetIntermediateFieldResult : Type 1 :=
  Σ x : MeetIntermediateFieldData, letI := x.a; letI := x.r; letI := x.u; IntermediateField x.R x.A
noncomputable abbrev MeetIntermediateFieldIntersection (x : MeetIntermediateFieldInput) : MeetIntermediateFieldResult := letI := x.a; letI := x.r; letI := x.u; ⟨x, IntermediateField.mk (Subalgebra.mk (Subsemiring.mk (Submonoid.mk (Subsemigroup.mk ((x.s : Set x.A) ∩ (x.t : Set x.A)) (fun p q => ⟨x.s.mul_mem p.1 q.1, x.t.mul_mem p.2 q.2⟩)) ⟨x.s.one_mem, x.t.one_mem⟩) (fun p q => ⟨x.s.add_mem p.1 q.1, x.t.add_mem p.2 q.2⟩) ⟨x.s.zero_mem, x.t.zero_mem⟩) (fun r => ⟨x.s.algebraMap_mem r, x.t.algebraMap_mem r⟩)) (fun _ p => ⟨x.s.inv_mem p.1, x.t.inv_mem p.2⟩)⟩
noncomputable abbrev MeetIntermediateFieldInfimum (x : MeetIntermediateFieldInput) : MeetIntermediateFieldResult := letI := x.a; letI := x.r; letI := x.u; ⟨x, x.s ⊓ x.t⟩
end
section
open CategoryTheory
structure CompositeMulHomData where
  A : Type
  B : Type
  C : Type
  [a : Mul A]
  [b : Mul B]
  [c : Mul C]
  f : A →ₙ* B
  g : B →ₙ* C
/-- Composable magma map pair. -/
noncomputable abbrev CompositeMulHomInput : Type 1 :=
  CompositeMulHomData
/-- Magma map composition value. -/
noncomputable abbrev CompositeMulHomResult : Type 1 :=
  Σ x : CompositeMulHomData, letI := x.a; letI := x.c; x.A →ₙ* x.C
noncomputable abbrev CompositeMulHomAssembly (x : CompositeMulHomInput) : CompositeMulHomResult := letI := x.a; letI := x.b; letI := x.c; ⟨x, MulHom.mk (fun y => x.g (x.f y)) (fun p q => (congrArg x.g (map_mul x.f p q)).trans (map_mul x.g _ _))⟩
noncomputable abbrev CompositeMulHomComposition (x : CompositeMulHomInput) : CompositeMulHomResult := letI := x.a; letI := x.b; letI := x.c; ⟨x, x.g.comp x.f⟩
end
section
open CategoryTheory
structure CompositeAddHomData where
  A : Type
  B : Type
  C : Type
  [a : Add A]
  [b : Add B]
  [c : Add C]
  f : A →ₙ+ B
  g : B →ₙ+ C
/-- Composable additive magma map pair. -/
noncomputable abbrev CompositeAddHomInput : Type 1 :=
  CompositeAddHomData
/-- Additive magma map composition value. -/
noncomputable abbrev CompositeAddHomResult : Type 1 :=
  Σ x : CompositeAddHomData, letI := x.a; letI := x.c; x.A →ₙ+ x.C
noncomputable abbrev CompositeAddHomAssembly (x : CompositeAddHomInput) : CompositeAddHomResult := letI := x.a; letI := x.b; letI := x.c; ⟨x, AddHom.mk (fun y => x.g (x.f y)) (fun p q => (congrArg x.g (map_add x.f p q)).trans (map_add x.g _ _))⟩
noncomputable abbrev CompositeAddHomComposition (x : CompositeAddHomInput) : CompositeAddHomResult := letI := x.a; letI := x.b; letI := x.c; ⟨x, x.g.comp x.f⟩
end
section
open CategoryTheory
structure CompositeMonoidHomData where
  A : Type
  B : Type
  C : Type
  [a : Monoid A]
  [b : Monoid B]
  [c : Monoid C]
  f : A →* B
  g : B →* C
/-- Composable monoid map pair. -/
noncomputable abbrev CompositeMonoidHomInput : Type 1 :=
  CompositeMonoidHomData
/-- Monoid map composition value. -/
noncomputable abbrev CompositeMonoidHomResult : Type 1 :=
  Σ x : CompositeMonoidHomData, letI := x.a; letI := x.c; x.A →* x.C
noncomputable abbrev CompositeMonoidHomAssembly (x : CompositeMonoidHomInput) : CompositeMonoidHomResult := letI := x.a; letI := x.b; letI := x.c; ⟨x, MonoidHom.mk (OneHom.mk (fun y => x.g (x.f y)) ((congrArg x.g (map_one x.f)).trans (map_one x.g))) (fun p q => (congrArg x.g (map_mul x.f p q)).trans (map_mul x.g _ _))⟩
noncomputable abbrev CompositeMonoidHomComposition (x : CompositeMonoidHomInput) : CompositeMonoidHomResult := letI := x.a; letI := x.b; letI := x.c; ⟨x, x.g.comp x.f⟩
end
section
open CategoryTheory
structure CompositeAddMonoidHomData where
  A : Type
  B : Type
  C : Type
  [a : AddMonoid A]
  [b : AddMonoid B]
  [c : AddMonoid C]
  f : A →+ B
  g : B →+ C
/-- Composable additive monoid map pair. -/
noncomputable abbrev CompositeAddMonoidHomInput : Type 1 :=
  CompositeAddMonoidHomData
/-- Additive monoid map composition value. -/
noncomputable abbrev CompositeAddMonoidHomResult : Type 1 :=
  Σ x : CompositeAddMonoidHomData, letI := x.a; letI := x.c; x.A →+ x.C
noncomputable abbrev CompositeAddMonoidHomAssembly (x : CompositeAddMonoidHomInput) : CompositeAddMonoidHomResult := letI := x.a; letI := x.b; letI := x.c; ⟨x, AddMonoidHom.mk (ZeroHom.mk (fun y => x.g (x.f y)) ((congrArg x.g (map_zero x.f)).trans (map_zero x.g))) (fun p q => (congrArg x.g (map_add x.f p q)).trans (map_add x.g _ _))⟩
noncomputable abbrev CompositeAddMonoidHomComposition (x : CompositeAddMonoidHomInput) : CompositeAddMonoidHomResult := letI := x.a; letI := x.b; letI := x.c; ⟨x, x.g.comp x.f⟩
end
section
open CategoryTheory
structure CompositeNonUnitalRingHomData where
  A : Type
  B : Type
  C : Type
  [a : Ring A]
  [b : Ring B]
  [c : Ring C]
  f : A →ₙ+* B
  g : B →ₙ+* C
/-- Composable nonunital ring map pair. -/
noncomputable abbrev CompositeNonUnitalRingHomInput : Type 1 :=
  CompositeNonUnitalRingHomData
/-- Nonunital ring map composition value. -/
noncomputable abbrev CompositeNonUnitalRingHomResult : Type 1 :=
  Σ x : CompositeNonUnitalRingHomData, letI := x.a; letI := x.c; x.A →ₙ+* x.C
noncomputable abbrev CompositeNonUnitalRingHomAssembly (x : CompositeNonUnitalRingHomInput) : CompositeNonUnitalRingHomResult := letI := x.a; letI := x.b; letI := x.c; ⟨x, NonUnitalRingHom.mk (MulHom.mk (fun y => x.g (x.f y)) (fun p q => (congrArg x.g (map_mul x.f p q)).trans (map_mul x.g _ _))) ((congrArg x.g (map_zero x.f)).trans (map_zero x.g)) (fun p q => (congrArg x.g (map_add x.f p q)).trans (map_add x.g _ _))⟩
noncomputable abbrev CompositeNonUnitalRingHomComposition (x : CompositeNonUnitalRingHomInput) : CompositeNonUnitalRingHomResult := letI := x.a; letI := x.b; letI := x.c; ⟨x, x.g.comp x.f⟩
end
section
open CategoryTheory
structure CompositeRingHomData where
  A : Type
  B : Type
  C : Type
  [a : Ring A]
  [b : Ring B]
  [c : Ring C]
  f : A →+* B
  g : B →+* C
/-- Composable ring map pair. -/
noncomputable abbrev CompositeRingHomInput : Type 1 :=
  CompositeRingHomData
/-- Ring map composition value. -/
noncomputable abbrev CompositeRingHomResult : Type 1 :=
  Σ x : CompositeRingHomData, letI := x.a; letI := x.c; x.A →+* x.C
noncomputable abbrev CompositeRingHomAssembly (x : CompositeRingHomInput) : CompositeRingHomResult := letI := x.a; letI := x.b; letI := x.c; ⟨x, RingHom.mk (MonoidHom.mk (OneHom.mk (fun y => x.g (x.f y)) ((congrArg x.g (map_one x.f)).trans (map_one x.g))) (fun p q => (congrArg x.g (map_mul x.f p q)).trans (map_mul x.g _ _))) ((congrArg x.g (map_zero x.f)).trans (map_zero x.g)) (fun p q => (congrArg x.g (map_add x.f p q)).trans (map_add x.g _ _))⟩
noncomputable abbrev CompositeRingHomComposition (x : CompositeRingHomInput) : CompositeRingHomResult := letI := x.a; letI := x.b; letI := x.c; ⟨x, x.g.comp x.f⟩
end
section
open CategoryTheory
structure CompositeMulEquivData where
  A : Type
  B : Type
  C : Type
  [a : Monoid A]
  [b : Monoid B]
  [c : Monoid C]
  f : A ≃* B
  g : B ≃* C
/-- Composable multiplicative equivalence pair. -/
noncomputable abbrev CompositeMulEquivInput : Type 1 :=
  CompositeMulEquivData
/-- Multiplicative equivalence composition value. -/
noncomputable abbrev CompositeMulEquivResult : Type 1 :=
  Σ x : CompositeMulEquivData, letI := x.a; letI := x.c; x.A ≃* x.C
noncomputable abbrev CompositeMulEquivAssembly (x : CompositeMulEquivInput) : CompositeMulEquivResult := letI := x.a; letI := x.b; letI := x.c; ⟨x, MulEquiv.mk (x.f.toEquiv.trans x.g.toEquiv) (fun p q => map_mul (x.f.trans x.g) p q)⟩
noncomputable abbrev CompositeMulEquivComposition (x : CompositeMulEquivInput) : CompositeMulEquivResult := letI := x.a; letI := x.b; letI := x.c; ⟨x, x.f.trans x.g⟩
end
section
open CategoryTheory
structure CompositeAddEquivData where
  A : Type
  B : Type
  C : Type
  [a : AddMonoid A]
  [b : AddMonoid B]
  [c : AddMonoid C]
  f : A ≃+ B
  g : B ≃+ C
/-- Composable additive equivalence pair. -/
noncomputable abbrev CompositeAddEquivInput : Type 1 :=
  CompositeAddEquivData
/-- Additive equivalence composition value. -/
noncomputable abbrev CompositeAddEquivResult : Type 1 :=
  Σ x : CompositeAddEquivData, letI := x.a; letI := x.c; x.A ≃+ x.C
noncomputable abbrev CompositeAddEquivAssembly (x : CompositeAddEquivInput) : CompositeAddEquivResult := letI := x.a; letI := x.b; letI := x.c; ⟨x, AddEquiv.mk (x.f.toEquiv.trans x.g.toEquiv) (fun p q => map_add (x.f.trans x.g) p q)⟩
noncomputable abbrev CompositeAddEquivComposition (x : CompositeAddEquivInput) : CompositeAddEquivResult := letI := x.a; letI := x.b; letI := x.c; ⟨x, x.f.trans x.g⟩
end
section
open CategoryTheory
structure CompositeRingEquivData where
  A : Type
  B : Type
  C : Type
  [a : Ring A]
  [b : Ring B]
  [c : Ring C]
  f : A ≃+* B
  g : B ≃+* C
/-- Composable ring equivalence pair. -/
noncomputable abbrev CompositeRingEquivInput : Type 1 :=
  CompositeRingEquivData
/-- Ring equivalence composition value. -/
noncomputable abbrev CompositeRingEquivResult : Type 1 :=
  Σ x : CompositeRingEquivData, letI := x.a; letI := x.c; x.A ≃+* x.C
noncomputable abbrev CompositeRingEquivAssembly (x : CompositeRingEquivInput) : CompositeRingEquivResult := letI := x.a; letI := x.b; letI := x.c; ⟨x, RingEquiv.mk (x.f.toEquiv.trans x.g.toEquiv) (fun p q => map_mul (x.f.trans x.g) p q) (fun p q => map_add (x.f.trans x.g) p q)⟩
noncomputable abbrev CompositeRingEquivComposition (x : CompositeRingEquivInput) : CompositeRingEquivResult := letI := x.a; letI := x.b; letI := x.c; ⟨x, x.f.trans x.g⟩
end
section
open CategoryTheory
structure CompositeAlgEquivData where
  R : Type
  [r : CommRing R]
  A : Type
  B : Type
  C : Type
  [a : Ring A]
  [b : Ring B]
  [c : Ring C]
  [u : Algebra R A]
  [v : Algebra R B]
  [w : Algebra R C]
  f : A ≃ₐ[R] B
  g : B ≃ₐ[R] C
/-- Composable algebra equivalence pair. -/
noncomputable abbrev CompositeAlgEquivInput : Type 1 :=
  CompositeAlgEquivData
/-- Algebra equivalence composition value. -/
noncomputable abbrev CompositeAlgEquivResult : Type 1 :=
  Σ x : CompositeAlgEquivData, letI := x.a; letI := x.c; letI := x.r; letI := x.u; letI := x.w; x.A ≃ₐ[x.R] x.C
noncomputable abbrev CompositeAlgEquivAssembly (x : CompositeAlgEquivInput) : CompositeAlgEquivResult := letI := x.a; letI := x.b; letI := x.c; letI := x.r; letI := x.u; letI := x.v; letI := x.w; ⟨x, AlgEquiv.mk (x.f.toEquiv.trans x.g.toEquiv) (fun p q => map_mul (x.f.trans x.g) p q) (fun p q => map_add (x.f.trans x.g) p q) (fun r => (x.f.trans x.g).commutes r)⟩
noncomputable abbrev CompositeAlgEquivComposition (x : CompositeAlgEquivInput) : CompositeAlgEquivResult := letI := x.a; letI := x.b; letI := x.c; letI := x.r; letI := x.u; letI := x.v; letI := x.w; ⟨x, x.f.trans x.g⟩
end
section
open CategoryTheory
structure CompositeAlgHomData where
  R : Type
  [r : CommRing R]
  A : Type
  B : Type
  C : Type
  [a : Ring A]
  [b : Ring B]
  [c : Ring C]
  [u : Algebra R A]
  [v : Algebra R B]
  [w : Algebra R C]
  f : A →ₐ[R] B
  g : B →ₐ[R] C
/-- Composable algebra morphism pair. -/
noncomputable abbrev CompositeAlgHomInput : Type 1 :=
  CompositeAlgHomData
/-- Algebra morphism composition value. -/
noncomputable abbrev CompositeAlgHomResult : Type 1 :=
  Σ x : CompositeAlgHomData, letI := x.a; letI := x.c; letI := x.r; letI := x.u; letI := x.w; x.A →ₐ[x.R] x.C
noncomputable abbrev CompositeAlgHomAssembly (x : CompositeAlgHomInput) : CompositeAlgHomResult := letI := x.a; letI := x.b; letI := x.c; letI := x.r; letI := x.u; letI := x.v; letI := x.w; ⟨x, AlgHom.mk (x.g.toRingHom.comp x.f.toRingHom) (fun r => (x.g.comp x.f).commutes r)⟩
noncomputable abbrev CompositeAlgHomComposition (x : CompositeAlgHomInput) : CompositeAlgHomResult := letI := x.a; letI := x.b; letI := x.c; letI := x.r; letI := x.u; letI := x.v; letI := x.w; ⟨x, x.g.comp x.f⟩
end
section
open CategoryTheory
structure CompositeLinearMapData where
  R : Type
  [r : CommRing R]
  A : Type
  B : Type
  C : Type
  [a : AddCommGroup A]
  [b : AddCommGroup B]
  [c : AddCommGroup C]
  [u : Module R A]
  [v : Module R B]
  [w : Module R C]
  f : A →ₗ[R] B
  g : B →ₗ[R] C
/-- Composable module map pair. -/
noncomputable abbrev CompositeLinearMapInput : Type 1 :=
  CompositeLinearMapData
/-- Module map composition value. -/
noncomputable abbrev CompositeLinearMapResult : Type 1 :=
  Σ x : CompositeLinearMapData, letI := x.a; letI := x.c; letI := x.r; letI := x.u; letI := x.w; x.A →ₗ[x.R] x.C
noncomputable abbrev CompositeLinearMapAssembly (x : CompositeLinearMapInput) : CompositeLinearMapResult := letI := x.a; letI := x.b; letI := x.c; letI := x.r; letI := x.u; letI := x.v; letI := x.w; ⟨x, LinearMap.mk (x.g.toAddHom.comp x.f.toAddHom) (fun r v => map_smul (x.g.comp x.f) r v)⟩
noncomputable abbrev CompositeLinearMapComposition (x : CompositeLinearMapInput) : CompositeLinearMapResult := letI := x.a; letI := x.b; letI := x.c; letI := x.r; letI := x.u; letI := x.v; letI := x.w; ⟨x, x.g.comp x.f⟩
end
section
open CategoryTheory
structure QATwoSidedMultiplicationData where
  R : Type
  [r : CommRing R]
  A : Type
  [a : Ring A]
  [u : Algebra R A]
  p : A
  q : A
  v : A
/-- Two sided algebra multiplication sample. -/
noncomputable abbrev QATwoSidedMultiplicationInput : Type 1 :=
  QATwoSidedMultiplicationData
noncomputable abbrev QATwoSidedMultiplicationLaw (x : QATwoSidedMultiplicationInput) : Prop := letI := x.r; letI := x.a; letI := x.u; LinearMap.mulLeft x.R x.p (LinearMap.mulRight x.R x.q x.v) = LinearMap.mulRight x.R x.q (LinearMap.mulLeft x.R x.p x.v)
end
section
open CategoryTheory
structure QARankOneEvaluationData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  f : M →ₗ[R] R
  y : M
  v : M
/-- Rank one operator evaluation sample. -/
noncomputable abbrev QARankOneEvaluationInput : Type 1 :=
  QARankOneEvaluationData
noncomputable abbrev QARankOneEvaluationLaw (x : QARankOneEvaluationInput) : Prop := letI := x.r; letI := x.m; letI := x.u; LinearMap.smulRight x.f x.y x.v = LinearMap.toSpanSingleton x.R x.M x.y (x.f x.v)
end
section
open CategoryTheory
structure QARestrictedLinearIdentityData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  s : Submodule R M
  v : s
/-- Submodule identity restriction sample. -/
noncomputable abbrev QARestrictedLinearIdentityInput : Type 1 :=
  QARestrictedLinearIdentityData
noncomputable abbrev QARestrictedLinearIdentityLaw (x : QARestrictedLinearIdentityInput) : Prop := letI := x.r; letI := x.m; letI := x.u; LinearMap.codRestrict x.s (LinearMap.domRestrict (LinearMap.id : x.M →ₗ[x.R] x.M) x.s) (fun z => z.property) x.v = x.v
end
section
open CategoryTheory
structure QASplitLinearSumsData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  f : M →ₗ[R] M
  g : M →ₗ[R] M
  v : M
/-- Linear sum evaluation sample. -/
noncomputable abbrev QASplitLinearSumsInput : Type 1 :=
  QASplitLinearSumsData
noncomputable abbrev QASplitLinearSumsLaw (x : QASplitLinearSumsInput) : Prop := letI := x.r; letI := x.m; letI := x.u; LinearMap.coprod x.f x.g (x.v, x.v) = (x.f + x.g) x.v
end
section
open CategoryTheory
structure QASingleCoordinateRetractionData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  I : Type
  [d : DecidableEq I]
  i : I
  v : M
/-- Single coordinate retraction sample. -/
noncomputable abbrev QASingleCoordinateRetractionInput : Type 1 :=
  QASingleCoordinateRetractionData
noncomputable abbrev QASingleCoordinateRetractionLaw (x : QASingleCoordinateRetractionInput) : Prop := letI := x.r; letI := x.m; letI := x.u; letI := x.d; (LinearMap.proj x.i : (x.I → x.M) →ₗ[x.R] x.M) ((LinearMap.single x.R (fun _ : x.I => x.M) x.i : x.M →ₗ[x.R] (x.I → x.M)) x.v) = x.v
end
section
open CategoryTheory
structure QAIndexedMapEvaluationData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  I : Type
  i : I
  v : M
  f : I → M →ₗ[R] M
/-- Coordinatewise linear map sample. -/
noncomputable abbrev QAIndexedMapEvaluationInput : Type 1 :=
  QAIndexedMapEvaluationData
noncomputable abbrev QAIndexedMapEvaluationLaw (x : QAIndexedMapEvaluationInput) : Prop := letI := x.r; letI := x.m; letI := x.u; (LinearMap.proj x.i : (x.I → x.M) →ₗ[x.R] x.M) (LinearMap.pi x.f x.v) = x.f x.i x.v
end
/-- a finitely supported function on a disjoint union with values in an additive type with zero -/
abbrev JBPlainSumSplit : Type _ := Σ A B M : Type, Σ _s : AddMonoid M, (A ⊕ B →₀ M)
noncomputable abbrev JBPlainSumSplitProperty (x : JBPlainSumSplit) : Prop := by
  rcases x with ⟨A,B,M,s,f⟩
  exact letI := s; ∀ a b, (Finsupp.sumFinsuppEquivProdFinsupp f).1 a = f (Sum.inl a) ∧ (Finsupp.sumFinsuppEquivProdFinsupp f).2 b = f (Sum.inr b)
/-- a finitely supported function on a disjoint union with values in an additive type with zero -/
abbrev JBAddSumSplit : Type _ := Σ A B M : Type, Σ _s : AddMonoid M, (A ⊕ B →₀ M)
noncomputable abbrev JBAddSumSplitProperty (x : JBAddSumSplit) : Prop := by
  rcases x with ⟨A,B,M,s,f⟩
  exact letI := s; ∀ a b, (Finsupp.sumFinsuppAddEquivProdFinsupp f).1 a = f (Sum.inl a) ∧ (Finsupp.sumFinsuppAddEquivProdFinsupp f).2 b = f (Sum.inr b)
/-- two order isomorphisms between preorders -/
abbrev JBOrderedSumAction : Type _ := Σ A B C D : Type, Σ _a : Preorder A, Σ _b : Preorder B, Σ _c : Preorder C, Σ _d : Preorder D, (A ≃o C) × (B ≃o D)
noncomputable abbrev JBOrderedSumActionProperty (x : JBOrderedSumAction) : Prop := by
  rcases x with ⟨A,B,C,D,h,i,j,l,f,g⟩
  exact letI := h; letI := i; letI := j; letI := l; ∀ a b, OrderIso.sumCongr f g (Sum.inl a) = Sum.inl (f a) ∧ OrderIso.sumCongr f g (Sum.inr b) = Sum.inr (g b)
/-- two order isomorphisms between preorders -/
abbrev JBLexSumAction : Type _ := Σ A B C D : Type, Σ _a : Preorder A, Σ _b : Preorder B, Σ _c : Preorder C, Σ _d : Preorder D, (A ≃o C) × (B ≃o D)
noncomputable abbrev JBLexSumActionProperty (x : JBLexSumAction) : Prop := by
  rcases x with ⟨A,B,C,D,h,i,j,l,f,g⟩
  exact letI := h; letI := i; letI := j; letI := l; ∀ a b, OrderIso.sumLexCongr f g (toLex (Sum.inl a)) = toLex (Sum.inl (f a)) ∧ OrderIso.sumLexCongr f g (toLex (Sum.inr b)) = toLex (Sum.inr (g b))
/-- two elements of a disjoint sum of preorders -/
abbrev JBSumComparisonLE : Type _ := Σ A B : Type, Σ _a : Preorder A, Σ _b : Preorder B, (A ⊕ B) × (A ⊕ B)
noncomputable abbrev JBSumComparisonLEProperty (x : JBSumComparisonLE) : Prop := by
  rcases x with ⟨A,B,h,i,u,v⟩
  exact letI := h; letI := i; Sum.Lex.toLexRelIsoLE u ≤ Sum.Lex.toLexRelIsoLE v ↔ Sum.Lex (· ≤ · : A → A → Prop) (· ≤ · : B → B → Prop) u v
/-- two elements of a disjoint sum of preorders -/
abbrev JBSumComparisonLT : Type _ := Σ A B : Type, Σ _a : Preorder A, Σ _b : Preorder B, (A ⊕ B) × (A ⊕ B)
noncomputable abbrev JBSumComparisonLTProperty (x : JBSumComparisonLT) : Prop := by
  rcases x with ⟨A,B,h,i,u,v⟩
  exact letI := h; letI := i; Sum.Lex.toLexRelIsoLT u < Sum.Lex.toLexRelIsoLT v ↔ Sum.Lex (· < · : A → A → Prop) (· < · : B → B → Prop) u v
/-- a natural number -/
abbrev JBParityCoding : Type _ := ℕ
noncomputable abbrev JBParityCodingProperty (x : JBParityCoding) : Prop := by
  rcases x with x
  exact Equiv.natSumNatEquivNat (Sum.inl x) = 2*x ∧ Equiv.natSumNatEquivNat (Sum.inr x) = 2*x+1
/-- a natural number -/
abbrev JBSignedCoding : Type _ := ℕ
noncomputable abbrev JBSignedCodingProperty (x : JBSignedCoding) : Prop := by
  rcases x with x
  exact Equiv.intEquivNatSumNat (Int.ofNat x) = Sum.inl x ∧ Equiv.intEquivNatSumNat (Int.negSucc x) = Sum.inr x
/-- two types with fixed encodings -/
abbrev JBSumEncodingLaw : Type _ := Σ A B : Type, Encodable A × Encodable B
noncomputable abbrev JBSumEncodingLawProperty (x : JBSumEncodingLaw) : Prop := by
  rcases x with ⟨A,B,h,i⟩
  exact letI := h; letI := i; ∀ (a : A) (b : B), Encodable.encodeSum (Sum.inl a : A ⊕ B) = 2*Encodable.encode a ∧ Encodable.encodeSum (Sum.inr b : A ⊕ B) = 2*Encodable.encode b + 1
/-- two predicates with decidable first predicate -/
abbrev JBUnionLeftTag : Type _ := Σ A : Type, Σ p _q : A → Prop, DecidablePred p
noncomputable abbrev JBUnionLeftTagProperty (x : JBUnionLeftTag) : Prop := by
  rcases x with ⟨A,p,q,h⟩
  exact letI := h; ∀ (x : {a // p a ∨ q a}) (hx : p x), subtypeOrLeftEmbedding p q x = Sum.inl ⟨x.val,hx⟩
/-- two disjoint predicates with decidable first predicate -/
abbrev JBUnionDisjointTag : Type _ := Σ A : Type, Σ p q : A → Prop, DecidablePred p × PLift (Disjoint p q)
noncomputable abbrev JBUnionDisjointTagProperty (x : JBUnionDisjointTag) : Prop := by
  rcases x with ⟨A,p,q,h,⟨d⟩⟩
  exact letI := h; ∀ (x : {a // p a ∨ q a}), subtypeOrEquiv p q d x = subtypeOrLeftEmbedding p q x
/-- a subset of a lattice -/
abbrev JBClosedSublattice : Type _ := Σ A : Type, Σ _s : Lattice A, Set A
noncomputable abbrev JBClosedSublatticeProperty (x : JBClosedSublattice) : Prop := by
  rcases x with ⟨A,s,x⟩
  exact letI := s; ∀ (u : SupClosed x) (v : InfClosed x), (Sublattice.mk x u v : Set A) = x
/-- a sublattice of a Boolean algebra -/
abbrev JBClosedBoolean : Type _ := Σ A : Type, Σ _s : BooleanAlgebra A, Sublattice A
noncomputable abbrev JBClosedBooleanProperty (x : JBClosedBoolean) : Prop := by
  rcases x with ⟨A,s,x⟩
  exact letI := s; ∀ (u : ∀ {a}, a ∈ x → aᶜ ∈ x) (v : ⊥ ∈ x), (BooleanSubalgebra.mk x u v : Set A) = (x : Set A)
/-- two elements of a preorder -/
abbrev JBClosedIntervalEnds : Type _ := Σ A : Type, Σ _s : Preorder A, A × A
noncomputable abbrev JBClosedIntervalEndsProperty (x : JBClosedIntervalEnds) : Prop := by
  rcases x with ⟨A,s,x⟩
  exact letI := s; ∀ (u : x.1 ≤ x.2), (NonemptyInterval.mk x u).toProd = x
/-- lattice map between Heyting algebras -/
abbrev JBHeytingUpgrade : Type _ := Σ A B : Type, Σ _a : HeytingAlgebra A, Σ _b : HeytingAlgebra B, LatticeHom A B
noncomputable abbrev JBHeytingUpgradeProperty (x : JBHeytingUpgrade) : Prop := by
  rcases x with ⟨A,B,h,i,f⟩
  exact letI := h; letI := i; ∀ (u : f ⊥ = ⊥) (v : ∀ a b, f (a ⇨ b) = f a ⇨ f b) (x : A), (HeytingHom.mk f u v) x = f x
/-- lattice map between coheyting algebras -/
abbrev JBCoheytingUpgrade : Type _ := Σ A B : Type, Σ _a : CoheytingAlgebra A, Σ _b : CoheytingAlgebra B, LatticeHom A B
noncomputable abbrev JBCoheytingUpgradeProperty (x : JBCoheytingUpgrade) : Prop := by
  rcases x with ⟨A,B,h,i,f⟩
  exact letI := h; letI := i; ∀ (u : f ⊤ = ⊤) (v : ∀ a b, f (a \ b) = f a \ f b) (x : A), (CoheytingHom.mk f u v) x = f x
section EndofunctorAlgebraArrowAssembly
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3172QData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ C
  A : Endofunctor.Algebra F
  B : Endofunctor.Algebra F
  f : A.a ⟶ B.a
  h : F.map f ≫ B.str = A.str ≫ f
abbrev JFNewCat3172QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3172QData C
open Classical in
noncomputable abbrev JFNewCat3172QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3172QInputOf C) : Prop := let x := Endofunctor.Algebra.mk (F := S.F) S.A.a S.A.str; let y := Endofunctor.Algebra.mk (F := S.F) S.B.a S.B.str; let g : x ⟶ y := Endofunctor.Algebra.Hom.mk S.f S.h; g.f = S.f
end EndofunctorAlgebraArrowAssembly
section EndofunctorCoalgebraArrowAssembly
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3173QData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ C
  A : Endofunctor.Coalgebra F
  B : Endofunctor.Coalgebra F
  f : A.V ⟶ B.V
  h : A.str ≫ F.map f = f ≫ B.str
abbrev JFNewCat3173QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3173QData C
open Classical in
noncomputable abbrev JFNewCat3173QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3173QInputOf C) : Prop := let x := Endofunctor.Coalgebra.mk (F := S.F) S.A.V S.A.str; let y := Endofunctor.Coalgebra.mk (F := S.F) S.B.V S.B.str; let g : x ⟶ y := Endofunctor.Coalgebra.Hom.mk S.f S.h; g.f = S.f
end EndofunctorCoalgebraArrowAssembly
section KleisliArrowRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3174QData (C : Type) [Leanify.Types.SmallCategory C] where
  T : CategoryTheory.Monad C
  X : C
  Y : C
  f : X ⟶ T.obj Y
abbrev JFNewCat3174QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3174QData C
open Classical in
noncomputable abbrev JFNewCat3174QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3174QInputOf C) : Prop := let g : Kleisli.mk S.T S.X ⟶ Kleisli.mk S.T S.Y := Kleisli.Hom.mk S.f; g.of = S.f
end KleisliArrowRecovery
section CokleisliArrowRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3175QData (C : Type) [Leanify.Types.SmallCategory C] where
  T : Comonad C
  X : C
  Y : C
  f : T.obj X ⟶ Y
abbrev JFNewCat3175QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3175QData C
open Classical in
noncomputable abbrev JFNewCat3175QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3175QInputOf C) : Prop := let g : Cokleisli.mk S.T S.X ⟶ Cokleisli.mk S.T S.Y := Cokleisli.Hom.mk S.f; g.of = S.f
end CokleisliArrowRecovery
section ElementCategoryArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3176QData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  X : C
  Y : C
  f : X ⟶ Y
  x : F.obj X
  y : F.obj Y
  h : F.map f x = y
abbrev JFNewCat3176QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3176QData C
open Classical in
noncomputable abbrev JFNewCat3176QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3176QInputOf C) : Prop := let a := Functor.Elements.mk (F := S.F) (obj := S.X) S.x; let b := Functor.Elements.mk (F := S.F) (obj := S.Y) S.y; let g : a ⟶ b := Functor.Elements.Hom.mk S.f S.h; g.hom = S.f
end ElementCategoryArrows
section KaroubiArrowRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3177QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : Idempotents.Karoubi C
  Y : Idempotents.Karoubi C
  f : X.X ⟶ Y.X
  h : X.p ≫ f ≫ Y.p = f
abbrev JFNewCat3177QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3177QData C
open Classical in
noncomputable abbrev JFNewCat3177QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3177QInputOf C) : Prop := let g : S.X ⟶ S.Y := Idempotents.Karoubi.Hom.mk S.f S.h; g.f = S.f
end KaroubiArrowRecovery
section BipointedAssembly
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3178QData (C : Type) where
  X : C × C
  Y : C × C
  f : C → C
  h : f X.1 = Y.1
  k : f X.2 = Y.2
abbrev JFNewCat3178QInputOf (C : Type) := JFNewCat3178QData C
open Classical in
noncomputable abbrev JFNewCat3178QLawOf {C : Type} (S : JFNewCat3178QInputOf C) : Prop := let g : Bipointed.mk C S.X ⟶ Bipointed.mk C S.Y := Bipointed.Hom.mk S.f S.h S.k; g.toFun = S.f
end BipointedAssembly
section WideShapeLegIdentities
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3179QData (C : Type) where
  j : C
abbrev JFNewCat3179QInputOf (C : Type) := JFNewCat3179QData C
open Classical in
noncomputable abbrev JFNewCat3179QLawOf {C : Type} (S : JFNewCat3179QInputOf C) : Prop := let i : WidePullbackShape C := none; let j : WidePullbackShape C := some S.j; let k : WidePushoutShape C := none; let l : WidePushoutShape C := some S.j; let f : j ⟶ i := WidePullbackShape.Hom.term S.j; let g : k ⟶ l := WidePushoutShape.Hom.init S.j; let a : i ⟶ i := WidePullbackShape.Hom.id i; let b : k ⟶ k := WidePushoutShape.Hom.id k; f ≫ a = f ∧ b ≫ g = g
end WideShapeLegIdentities
section BiconeVertexCompositions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3180QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFNewCat3180QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3180QData C
open Classical in
noncomputable abbrev JFNewCat3180QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3180QInputOf C) : Prop := let g : CategoryTheory.Bicone.diagram S.X ⟶ CategoryTheory.Bicone.diagram S.Y := BiconeHom.diagram S.f; let l : CategoryTheory.Bicone.left ⟶ CategoryTheory.Bicone.diagram S.X := BiconeHom.left S.X; let r : CategoryTheory.Bicone.right ⟶ CategoryTheory.Bicone.diagram S.X := BiconeHom.right S.X; l ≫ g = BiconeHom.left S.Y ∧ r ≫ g = BiconeHom.right S.Y
end BiconeVertexCompositions
section BiconeVertexIdentities
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3181QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
abbrev JFNewCat3181QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3181QData C
open Classical in
noncomputable abbrev JFNewCat3181QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3181QInputOf C) : Prop := let l : CategoryTheory.Bicone.left ⟶ CategoryTheory.Bicone.diagram S.X := BiconeHom.left S.X; let r : CategoryTheory.Bicone.right ⟶ CategoryTheory.Bicone.diagram S.X := BiconeHom.right S.X; let a : (CategoryTheory.Bicone.left : CategoryTheory.Bicone C) ⟶ CategoryTheory.Bicone.left := BiconeHom.left_id; let b : (CategoryTheory.Bicone.right : CategoryTheory.Bicone C) ⟶ CategoryTheory.Bicone.right := BiconeHom.right_id; a ≫ l = l ∧ b ≫ r = r
end BiconeVertexIdentities
section WalkingSpanLegIdentification
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3182QData (C : Type) [Leanify.Types.SmallCategory C] where
  F : WalkingSpan ⥤ C
abbrev JFNewCat3182QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3182QData C
open Classical in
noncomputable abbrev JFNewCat3182QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3182QInputOf C) : Prop := let l : WalkingSpan.zero ⟶ WalkingSpan.left := WalkingSpan.Hom.fst; let r : WalkingSpan.zero ⟶ WalkingSpan.right := WalkingSpan.Hom.snd; S.F.map (𝟙 _ ≫ l) = S.F.map l ∧ S.F.map (𝟙 _ ≫ r) = S.F.map r
end WalkingSpanLegIdentification
section WalkingCospanLegIdentification
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3183QData (C : Type) [Leanify.Types.SmallCategory C] where
  F : WalkingCospan ⥤ C
abbrev JFNewCat3183QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3183QData C
open Classical in
noncomputable abbrev JFNewCat3183QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3183QInputOf C) : Prop := let l : WalkingCospan.left ⟶ WalkingCospan.one := WalkingCospan.Hom.inl; let r : WalkingCospan.right ⟶ WalkingCospan.one := WalkingCospan.Hom.inr; S.F.map (𝟙 _ ≫ l) = S.F.map l ∧ S.F.map (𝟙 _ ≫ r) = S.F.map r
end WalkingCospanLegIdentification
section AdjunctionCoreAssembly
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3184QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D ⥤ C
  A : F ⊣ G
abbrev JFNewCat3184QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3184QData C
open Classical in
noncomputable abbrev JFNewCat3184QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3184QInputOf C) : Prop := letI := S.d; let a := Adjunction.mk (F := S.F) (G := S.G) S.A.unit S.A.counit S.A.left_triangle_components S.A.right_triangle_components; a = S.A
end AdjunctionCoreAssembly
section AdjointChainAssembly
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3185QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D ⥤ C
  H : C ⥤ D
  I : D ⥤ C
  A : F ⊣ G
  B : G ⊣ H
  E : H ⊣ I
abbrev JFNewCat3185QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3185QData C
open Classical in
noncomputable abbrev JFNewCat3185QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3185QInputOf C) : Prop := letI := S.d; let t := Adjunction.Triple.mk S.A S.B; let q := Adjunction.Quadruple.mk S.A S.B S.E; t.adj₂ = q.adj₂
end AdjointChainAssembly
section EquivalenceIsomorphismAssembly
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3186QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : C ≌ D
abbrev JFNewCat3186QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3186QData C
open Classical in
noncomputable abbrev JFNewCat3186QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3186QInputOf C) : Prop := letI := S.d; let e := CategoryTheory.Equivalence.mk' S.E.functor S.E.inverse S.E.unitIso S.E.counitIso S.E.functor_unitIso_comp; e.functor = S.E.functor ∧ e.inverse = S.E.inverse
end EquivalenceIsomorphismAssembly
section TypeMorphismAssembly
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3187QData (C : Type) where
  Y : Type
  f : C → Y
  x : C
abbrev JFNewCat3187QInputOf (C : Type) := JFNewCat3187QData C
open Classical in
noncomputable abbrev JFNewCat3187QLawOf {C : Type} (S : JFNewCat3187QInputOf C) : Prop := (TypeCat.Fun.mk S.f).toFun S.x = S.f S.x
end TypeMorphismAssembly
section SimplicialEdgeEndpoints
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3188QData (C : Type) where
  n : ℕ
  f : C → Fin n
  i : C
abbrev JFNewCat3188QInputOf (C : Type) := JFNewCat3188QData C
open Classical in
noncomputable abbrev JFNewCat3188QLawOf {C : Type} (S : JFNewCat3188QInputOf C) : Prop := let k := S.f S.i; let e := SimplexCategory.mkOfSucc k; e.toOrderHom 0 = k.castSucc ∧ e.toOrderHom 1 = k.succ
end SimplicialEdgeEndpoints
section SimplicialCutComparison
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3189QData (C : Type) where
  n : ℕ
  f : C → Fin (n + 2)
  i : C
  j : Fin (n + 1)
abbrev JFNewCat3189QInputOf (C : Type) := JFNewCat3189QData C
open Classical in
noncomputable abbrev JFNewCat3189QLawOf {C : Type} (S : JFNewCat3189QInputOf C) : Prop := let k := S.f S.i; (SSet.stdSimplex.objMk₁.{0} k) S.j = (SimplexCategory.toMk₁ k).toOrderHom S.j
end SimplicialCutComparison
section SimplicialVertexCoordinates
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3190QData (C : Type) where
  n : ℕ
  f : C → Fin (n + 1)
  i : C
abbrev JFNewCat3190QInputOf (C : Type) := JFNewCat3190QData C
open Classical in
noncomputable abbrev JFNewCat3190QLawOf {C : Type} (S : JFNewCat3190QInputOf C) : Prop := let k := S.f S.i; SSet.stdSimplex.obj₀Equiv.{0} (n := S.n) (SSet.stdSimplex.objMk.{0} (m := Opposite.op (SimplexCategory.mk 0)) (n := SimplexCategory.mk S.n) (OrderHom.const _ k)) = k
end SimplicialVertexCoordinates
section NondegenerateSimplexAssemblies
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3191QData (C : Type) where
  X : C → SSet.{0}
  i : C
  x : (X i).N
abbrev JFNewCat3191QInputOf (C : Type) := JFNewCat3191QData C
open Classical in
noncomputable abbrev JFNewCat3191QLawOf {C : Type} (S : JFNewCat3191QInputOf C) : Prop := let t := S.x; SSet.N.mk (X := S.X S.i) t.simplex t.nonDegenerate = SSet.N.mk' (X := S.X S.i) t.toS t.nonDegenerate
end NondegenerateSimplexAssemblies
section FunctorObjectApplicationAssembly
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3192QData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ C
  G : C ⥤ C
  A : C ⥤ Type
  t : Functor.HomObj F G A
  c : C
  a : A.obj c
abbrev JFNewCat3192QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3192QData C
open Classical in
noncomputable abbrev JFNewCat3192QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3192QInputOf C) : Prop := let u := Functor.HomObj.mk (F := S.F) (G := S.G) (A := S.A) S.t.app S.t.naturality; u.app S.c S.a = S.t.app S.c S.a
end FunctorObjectApplicationAssembly

section
structure JBFiniteLinearLiftOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : E ≃ₗ[ℝ] E
  fin : FiniteDimensional ℝ E
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBFiniteLinearLiftFirstOf (z : JBFiniteLinearLiftOf E) : E :=
  letI := z.fin; LinearEquiv.toContinuousLinearEquiv z.f z.x
noncomputable abbrev JBFiniteLinearLiftSecondOf (z : JBFiniteLinearLiftOf E) : E :=
  z.f z.x
noncomputable abbrev JBFiniteLinearLiftTest0Of (z : JBFiniteLinearLiftOf E) : Prop :=
  letI := z.fin; z.f.toContinuousLinearEquiv.toLinearEquiv = z.f
noncomputable abbrev JBFiniteLinearLiftTest1Of (z : JBFiniteLinearLiftOf E) : Prop :=
  letI := z.fin; z.f.toContinuousLinearEquiv.symm (z.f z.x) = z.x
end
section
structure JBOrderTopologyLiftOf (E : Type) [PartialOrder E] where
  t : TopologicalSpace E
  h : @OrderTopology E t _
  f : E ≃o E
  x : E
variable {E : Type} [PartialOrder E]
noncomputable abbrev JBOrderTopologyLiftFirstOf (z : JBOrderTopologyLiftOf E) : E :=
  letI := z.t; letI := z.h; OrderIso.toHomeomorph z.f z.x
noncomputable abbrev JBOrderTopologyLiftSecondOf (z : JBOrderTopologyLiftOf E) : E :=
  z.f z.x
noncomputable abbrev JBOrderTopologyLiftTest0Of (z : JBOrderTopologyLiftOf E) : Prop :=
  letI := z.t; letI := z.h; z.f.toHomeomorph.symm (z.f z.x) = z.x
end
section
structure JBConeRestrictionOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  c : ConvexCone ℝ E
  x : c
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBConeRestrictionFirstOf (z : JBConeRestrictionOf E) : E :=
  z.x.val
noncomputable abbrev JBConeRestrictionSecondOf (z : JBConeRestrictionOf E) : E :=
  (⟨z.x.val,z.x.property⟩ : (ConvexCone.mk z.c.carrier z.c.smul_mem' z.c.add_mem' : ConvexCone ℝ E)).val
noncomputable abbrev JBConeRestrictionTest0Of (z : JBConeRestrictionOf E) : Prop :=
  ‖z.x.val‖ ∈ ConvexCone.positive ℝ ℝ
noncomputable abbrev JBConeRestrictionTest1Of (z : JBConeRestrictionOf E) : Prop :=
  ‖z.x.val‖ ∈ ConvexCone.strictlyPositive ℝ ℝ ↔ z.x.val ≠ 0
end
section
structure JBJointIndependenceOf (E : Type) [MeasurableSpace E] where
  μ : MeasureTheory.Measure E
  m : ℕ → MeasurableSpace E
  ind : ProbabilityTheory.iIndep m μ
  i : ℕ
  j : ℕ
  hne : i ≠ j
  x : E
variable {E : Type} [MeasurableSpace E]
noncomputable abbrev JBJointIndependenceFirstOf (z : JBJointIndependenceOf E) : E :=
  z.x
noncomputable abbrev JBJointIndependenceTest0Of (z : JBJointIndependenceOf E) : Prop :=
  ProbabilityTheory.Indep (z.m z.i) (z.m z.j) z.μ
noncomputable abbrev JBJointIndependenceTest1Of (z : JBJointIndependenceOf E) : Prop :=
  ProbabilityTheory.Indep (z.m z.j) (z.m z.i) z.μ
end
section
structure JBBoundedAdditiveLawOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : NormedAddGroupHom E E
  S : AddSubgroup E
  x : S
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBBoundedAdditiveLawFirstOf (z : JBBoundedAdditiveLawOf E) : E :=
  NormedAddGroupHom.mk z.f.toFun z.f.map_add' z.f.bound' (NormedAddGroupHom.incl z.S z.x)
noncomputable abbrev JBBoundedAdditiveLawSecondOf (z : JBBoundedAdditiveLawOf E) : E :=
  z.f z.x.val
noncomputable abbrev JBBoundedAdditiveLawTest0Of (z : JBBoundedAdditiveLawOf E) : Prop :=
  z.x.val ∈ NormedAddGroupHom.ker z.f ↔ z.f z.x.val = 0
noncomputable abbrev JBBoundedAdditiveLawTest1Of (z : JBBoundedAdditiveLawOf E) : Prop :=
  z.f z.x.val ∈ NormedAddGroupHom.range z.f
noncomputable abbrev JBBoundedAdditiveLawTest2Of (z : JBBoundedAdditiveLawOf E) : Prop :=
  NormedAddGroupHom.comp z.f (NormedAddGroupHom.id E) = z.f
end
section
structure JBContinuousAffineLawOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : ContinuousAffineMap ℝ E E
  g : ContinuousAffineMap ℝ E E
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBContinuousAffineLawFirstOf (z : JBContinuousAffineLawOf E) : E :=
  ContinuousAffineMap.comp z.f z.g z.x
noncomputable abbrev JBContinuousAffineLawSecondOf (z : JBContinuousAffineLawOf E) : E :=
  z.f (z.g z.x)
noncomputable abbrev JBContinuousAffineLawTest0Of (z : JBContinuousAffineLawOf E) : Prop :=
  (ContinuousAffineMap.mk z.f.toAffineMap z.f.cont : ContinuousAffineMap ℝ E E) z.x = z.f z.x
noncomputable abbrev JBContinuousAffineLawTest1Of (z : JBContinuousAffineLawOf E) : Prop :=
  (ContinuousAffineMap.id ℝ E).comp z.f = z.f
noncomputable abbrev JBContinuousAffineLawTest2Of (z : JBContinuousAffineLawOf E) : Prop :=
  (ContinuousAffineMap.const ℝ E z.x).comp z.f z.x = z.x
noncomputable abbrev JBContinuousAffineLawTest3Of (z : JBContinuousAffineLawOf E) : Prop :=
  ContinuousAffineMap.prod z.f z.g z.x = ContinuousAffineMap.prodMap z.f z.g (z.x,z.x)
end
section
structure JBCompactBoundLawOf (E : Type) [MetricSpace E] where
  c : CompactSpace E
  f : ContinuousMap E E
  S : Set E
  x : S
variable {E : Type} [MetricSpace E]
noncomputable abbrev JBCompactBoundLawFirstOf (z : JBCompactBoundLawOf E) : E :=
  letI := z.c; BoundedContinuousFunction.mkOfCompact z.f z.x.val
noncomputable abbrev JBCompactBoundLawSecondOf (z : JBCompactBoundLawOf E) : E :=
  z.f z.x.val
noncomputable abbrev JBCompactBoundLawTest0Of (z : JBCompactBoundLawOf E) : Prop :=
  letI := z.c; let f := BoundedContinuousFunction.mkOfCompact z.f; BoundedContinuousFunction.domRestrict f z.S z.x = z.f z.x.val
noncomputable abbrev JBCompactBoundLawTest1Of (z : JBCompactBoundLawOf E) : Prop :=
  letI := z.c; let f := BoundedContinuousFunction.mkOfCompact z.f; BoundedContinuousFunction.mk z.f f.map_bounded' = f
noncomputable abbrev JBCompactBoundLawTest2Of (z : JBCompactBoundLawOf E) : Prop :=
  BoundedContinuousFunction.const E z.x.val (z.f z.x.val) = z.x.val
end
section
structure JBLocallyConstantLawOf (E : Type) [TopologicalSpace E] where
  f : LocallyConstant E E
  g : E → E
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBLocallyConstantLawFirstOf (z : JBLocallyConstantLawOf E) : E :=
  LocallyConstant.map z.g z.f z.x
noncomputable abbrev JBLocallyConstantLawSecondOf (z : JBLocallyConstantLawOf E) : E :=
  z.g (z.f z.x)
noncomputable abbrev JBLocallyConstantLawTest0Of (z : JBLocallyConstantLawOf E) : Prop :=
  LocallyConstant.toContinuousMap z.f z.x = z.f z.x
noncomputable abbrev JBLocallyConstantLawTest1Of (z : JBLocallyConstantLawOf E) : Prop :=
  LocallyConstant.const E z.x (z.g z.x) = z.x
end
section
structure JBPathConstructionLawOf (E : Type) [TopologicalSpace E] where
  x : E
  y : E
  f : ContinuousMap unitInterval E
  h : f 0 = x
  i : f 1 = y
  t : unitInterval
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBPathConstructionLawFirstOf (z : JBPathConstructionLawOf E) : E :=
  (Path.mk z.f z.h z.i : Path z.x z.y) z.t
noncomputable abbrev JBPathConstructionLawSecondOf (z : JBPathConstructionLawOf E) : E :=
  z.f z.t
noncomputable abbrev JBPathConstructionLawTest0Of (z : JBPathConstructionLawOf E) : Prop :=
  (Path.mk z.f z.h z.i : Path z.x z.y) 0 = z.x
noncomputable abbrev JBPathConstructionLawTest1Of (z : JBPathConstructionLawOf E) : Prop :=
  (Path.mk z.f z.h z.i : Path z.x z.y) 1 = z.y
end
section
structure JBSimpleFunctionAssemblyOf (E : Type) [MeasurableSpace E] where
  f : MeasureTheory.SimpleFunc E E
  x : E
  g : E → E
variable {E : Type} [MeasurableSpace E]
noncomputable abbrev JBSimpleFunctionAssemblyFirstOf (z : JBSimpleFunctionAssemblyOf E) : E :=
  MeasureTheory.SimpleFunc.map z.g z.f z.x
noncomputable abbrev JBSimpleFunctionAssemblySecondOf (z : JBSimpleFunctionAssemblyOf E) : E :=
  z.g (z.f z.x)
noncomputable abbrev JBSimpleFunctionAssemblyTest0Of (z : JBSimpleFunctionAssemblyOf E) : Prop :=
  MeasureTheory.SimpleFunc.const E z.x (z.f z.x) = z.x
noncomputable abbrev JBSimpleFunctionAssemblyTest1Of (z : JBSimpleFunctionAssemblyOf E) : Prop :=
  z.f z.x ∈ MeasureTheory.SimpleFunc.range z.f
noncomputable abbrev JBSimpleFunctionAssemblyTest2Of (z : JBSimpleFunctionAssemblyOf E) : Prop :=
  (MeasureTheory.SimpleFunc.mk z.f.toFun z.f.measurableSet_fiber' z.f.finite_range' : MeasureTheory.SimpleFunc E E) z.x = z.f z.x
noncomputable abbrev JBSimpleFunctionAssemblyTest3Of (z : JBSimpleFunctionAssemblyOf E) : Prop :=
  MeasureTheory.SimpleFunc.pair z.f z.f z.x = (z.f z.x,z.f z.x)
end
section
structure JBCurriedFallbackOf (E : Type) [TopologicalSpace E] where
  f : ContinuousMap (E × E) E
  x : E
  y : E
  d : ContinuousMap E E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBCurriedFallbackFirstOf (z : JBCurriedFallbackOf E) : E :=
  ContinuousMap.curry z.f z.x z.y
noncomputable abbrev JBCurriedFallbackSecondOf (z : JBCurriedFallbackOf E) : E :=
  z.f (z.x,z.y)
noncomputable abbrev JBCurriedFallbackTest0Of (z : JBCurriedFallbackOf E) : Prop :=
  ContinuousMap.mkD (z.f.curry z.x) z.d = z.f.curry z.x
end
section
structure JBSumHomeoLawOf (E : Type) [TopologicalSpace E] where
  x : E
  f : Homeomorph E E
  g : E ⊕ E → E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBSumHomeoLawFirstOf (z : JBSumHomeoLawOf E) : E :=
  z.f z.x
noncomputable abbrev JBSumHomeoLawSecondOf (z : JBSumHomeoLawOf E) : E :=
  z.f.toEquiv z.x
noncomputable abbrev JBSumHomeoLawTest0Of (z : JBSumHomeoLawOf E) : Prop :=
  let e := Homeomorph.sumComm E E; e.symm (e (Sum.inl z.x)) = (Sum.inl z.x)
noncomputable abbrev JBSumHomeoLawTest1Of (z : JBSumHomeoLawOf E) : Prop :=
  let e := Homeomorph.sumAssoc E E E; e.symm (e (Sum.inl (Sum.inr z.x))) = (Sum.inl (Sum.inr z.x))
noncomputable abbrev JBSumHomeoLawTest2Of (z : JBSumHomeoLawOf E) : Prop :=
  let e := Homeomorph.sumSumSumComm E E E E; e.symm (e (Sum.inl (Sum.inr z.x))) = (Sum.inl (Sum.inr z.x))
noncomputable abbrev JBSumHomeoLawTest3Of (z : JBSumHomeoLawOf E) : Prop :=
  let e := Homeomorph.emptySum E Empty; e.symm (e (Sum.inr z.x)) = (Sum.inr z.x)
noncomputable abbrev JBSumHomeoLawTest4Of (z : JBSumHomeoLawOf E) : Prop :=
  let e := Homeomorph.sumEmpty E Empty; e.symm (e (Sum.inl z.x)) = (Sum.inl z.x)
noncomputable abbrev JBSumHomeoLawTest5Of (z : JBSumHomeoLawOf E) : Prop :=
  let e := Homeomorph.sumCongr z.f z.f; e.symm (e (Sum.inr z.x)) = (Sum.inr z.x)
noncomputable abbrev JBSumHomeoLawTest6Of (z : JBSumHomeoLawOf E) : Prop :=
  let e := Homeomorph.sumPiEquivProdPi E E (fun _ => E); e.symm (e (z.g)) = (z.g)
noncomputable abbrev JBSumHomeoLawTest7Of (z : JBSumHomeoLawOf E) : Prop :=
  let e := Homeomorph.sumArrowHomeomorphProdArrow (X := E) (ι := E) (ι' := E); e.symm (e (z.g)) = (z.g)
end
section
structure JBSumMeasLawOf (E : Type) [MeasurableSpace E] where
  x : E
  f : MeasurableEquiv E E
  g : E ⊕ E → E
variable {E : Type} [MeasurableSpace E]
noncomputable abbrev JBSumMeasLawFirstOf (z : JBSumMeasLawOf E) : E :=
  z.f z.x
noncomputable abbrev JBSumMeasLawSecondOf (z : JBSumMeasLawOf E) : E :=
  z.f.toEquiv z.x
noncomputable abbrev JBSumMeasLawTest0Of (z : JBSumMeasLawOf E) : Prop :=
  let e := MeasurableEquiv.sumCongr z.f z.f; e.symm (e (Sum.inr z.x)) = (Sum.inr z.x)
noncomputable abbrev JBSumMeasLawTest1Of (z : JBSumMeasLawOf E) : Prop :=
  let e := MeasurableEquiv.prodSumDistrib E E E; e.symm (e ((z.x, Sum.inr z.x))) = ((z.x, Sum.inr z.x))
noncomputable abbrev JBSumMeasLawTest2Of (z : JBSumMeasLawOf E) : Prop :=
  let e := MeasurableEquiv.sumProdDistrib E E E; e.symm (e ((Sum.inr z.x,z.x))) = ((Sum.inr z.x,z.x))
noncomputable abbrev JBSumMeasLawTest3Of (z : JBSumMeasLawOf E) : Prop :=
  let e := MeasurableEquiv.sumProdSum E E E E; e.symm (e ((Sum.inr z.x,Sum.inl z.x))) = ((Sum.inr z.x,Sum.inl z.x))
noncomputable abbrev JBSumMeasLawTest4Of (z : JBSumMeasLawOf E) : Prop :=
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : E ⊕ E => E); e.symm (e (z.g)) = (z.g)
end
section
open CategoryTheory
structure JQScalarInclusionsData where
  R : Type
  [r : CommRing R]
  A : Type
  [a : Ring A]
  [u : Algebra R A]
  s : Subalgebra R A
  c : R
/-- Marked subalgebra scalar. -/
noncomputable abbrev JQScalarInclusionsInput : Type 1 :=
  JQScalarInclusionsData
noncomputable abbrev JQScalarInclusionsLaw0 (x : JQScalarInclusionsInput) : Prop := letI := x.r; letI := x.a; letI := x.u; Subalgebra.val x.s (algebraMap x.R x.s x.c) = Algebra.linearMap x.R x.A x.c
noncomputable abbrev JQScalarInclusionsLaw1 (x : JQScalarInclusionsInput) : Prop := letI := x.r; letI := x.a; letI := x.u; ∀ b : x.A, Algebra.lmul x.R x.A (Algebra.linearMap x.R x.A x.c) b = x.c • b
end
section
open CategoryTheory
structure JQIntermediateFieldTowersData where
  R : Type
  [r : Field R]
  A : Type
  [a : Field A]
  [u : Algebra R A]
  s : IntermediateField R A
  t : IntermediateField R A
  h : s ≤ t
  v : s
/-- Marked intermediate field tower. -/
noncomputable abbrev JQIntermediateFieldTowersInput : Type 1 :=
  JQIntermediateFieldTowersData
noncomputable abbrev JQIntermediateFieldTowersLaw0 (x : JQIntermediateFieldTowersInput) : Prop := letI := x.r; letI := x.a; letI := x.u; IntermediateField.val x.t (IntermediateField.inclusion x.h x.v) = IntermediateField.val x.s x.v
noncomputable abbrev JQIntermediateFieldTowersLaw1 (x : JQIntermediateFieldTowersInput) : Prop := letI := x.r; letI := x.a; letI := x.u; Subfield.subtype x.s.toSubfield x.v = IntermediateField.val x.s x.v
end
section
open CategoryTheory
structure JQFieldMapImagesData where
  R : Type
  [r : Field R]
  A : Type
  [a : Field A]
  [u : Algebra R A]
  B : Type
  [b : Field B]
  [w : Algebra R B]
  f : A →ₐ[R] B
  v : A
/-- Marked field algebra homomorphism. -/
noncomputable abbrev JQFieldMapImagesInput : Type 1 :=
  JQFieldMapImagesData
noncomputable abbrev JQFieldMapImagesLaw0 (x : JQFieldMapImagesInput) : Prop := letI := x.r; letI := x.a; letI := x.u; letI := x.b; letI := x.w; x.f x.v ∈ AlgHom.fieldRange x.f
noncomputable abbrev JQFieldMapImagesLaw1 (x : JQFieldMapImagesInput) : Prop := letI := x.r; letI := x.a; letI := x.u; letI := x.b; letI := x.w; Subalgebra.val x.f.range (AlgHom.rangeRestrict x.f x.v) = x.f x.v
noncomputable abbrev JQFieldMapImagesLaw2 (x : JQFieldMapImagesInput) : Prop := letI := x.r; letI := x.a; letI := x.u; letI := x.b; letI := x.w; (AlgHom.ofClass x.f : x.A →ₐ[x.R] x.B) x.v = x.f x.v
end
section
open CategoryTheory
structure JQAffineFlagInclusionData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  P : Type
  [p : AddTorsor M P]
  s : AffineSubspace R P
  t : AffineSubspace R P
  h : s ≤ t
  v : s
/-- Pointed affine flag. -/
noncomputable abbrev JQAffineFlagInclusionInput : Type 1 :=
  JQAffineFlagInclusionData
noncomputable abbrev JQAffineFlagInclusionLaw0 (x : JQAffineFlagInclusionInput) : Prop := letI := x.r; letI := x.m; letI := x.u; letI := x.p; letI : Nonempty x.s := ⟨x.v⟩; (AffineSubspace.inclusion x.h x.v).val = x.v.val
end
section
open CategoryTheory
structure JQLieIdealAdjointsData where
  R : Type
  [r : CommRing R]
  L : Type
  [l : LieRing L]
  [u : LieAlgebra R L]
  I : LieIdeal R L
  v : I
/-- Marked Lie ideal element. -/
noncomputable abbrev JQLieIdealAdjointsInput : Type 1 :=
  JQLieIdealAdjointsData
noncomputable abbrev JQLieIdealAdjointsLaw0 (x : JQLieIdealAdjointsInput) : Prop := letI := x.r; letI := x.l; letI := x.u; ∀ y : x.L, LieAlgebra.ad x.R x.L (LieIdeal.incl x.I x.v) y = ⁅x.v.val,y⁆
end
section
open CategoryTheory
structure JQMonoidHomRestrictionsData where
  A : Type
  B : Type
  [a : Group A]
  [b : Group B]
  f : A →* B
  s : Submonoid A
  v : s
/-- Marked group map restriction. -/
noncomputable abbrev JQMonoidHomRestrictionsInput : Type 1 :=
  JQMonoidHomRestrictionsData
noncomputable abbrev JQMonoidHomRestrictionsLaw0 (x : JQMonoidHomRestrictionsInput) : Prop := letI := x.a; letI := x.b; MonoidHom.domRestrict x.f x.s x.v = x.f (Submonoid.subtype x.s x.v)
noncomputable abbrev JQMonoidHomRestrictionsLaw1 (x : JQMonoidHomRestrictionsInput) : Prop := letI := x.a; letI := x.b; (x.v.val, MonoidHom.domRestrict x.f x.s x.v) ∈ MonoidHom.graph x.f
end
section
open CategoryTheory
structure JQAddMonoidHomRestrictionsData where
  A : Type
  B : Type
  [a : AddGroup A]
  [b : AddGroup B]
  f : A →+ B
  s : AddSubmonoid A
  v : s
/-- Marked additive group map restriction. -/
noncomputable abbrev JQAddMonoidHomRestrictionsInput : Type 1 :=
  JQAddMonoidHomRestrictionsData
noncomputable abbrev JQAddMonoidHomRestrictionsLaw0 (x : JQAddMonoidHomRestrictionsInput) : Prop := letI := x.a; letI := x.b; AddMonoidHom.domRestrict x.f x.s x.v = x.f (AddSubmonoid.subtype x.s x.v)
noncomputable abbrev JQAddMonoidHomRestrictionsLaw1 (x : JQAddMonoidHomRestrictionsInput) : Prop := letI := x.a; letI := x.b; (x.v.val, AddMonoidHom.domRestrict x.f x.s x.v) ∈ AddMonoidHom.graph x.f
end
section
open CategoryTheory
structure JQFixedGraphData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  f : M →ₗ[R] M
  v : M
/-- Linear graph evaluation pair. -/
noncomputable abbrev JQFixedGraphInput : Type 1 :=
  JQFixedGraphData
noncomputable abbrev JQFixedGraphLaw0 (x : JQFixedGraphInput) : Prop := letI := x.r; letI := x.m; letI := x.u; x.v ∈ LinearMap.fixedSubmodule x.f ↔ (x.v,x.v) ∈ LinearMap.graph x.f
noncomputable abbrev JQFixedGraphLaw1 (x : JQFixedGraphInput) : Prop := letI := x.r; letI := x.m; letI := x.u; (LinearMap.rangeRestrict x.f x.v).val = x.f x.v
end
section
open CategoryTheory
structure JQBilinearCompositionData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  f : M →ₗ[R] M →ₗ[R] M
  g : M →ₗ[R] M
/-- Bilinear composition diagram. -/
noncomputable abbrev JQBilinearCompositionInput : Type 1 :=
  JQBilinearCompositionData
noncomputable abbrev JQBilinearCompositionLaw0 (x : JQBilinearCompositionInput) : Prop := letI := x.r; letI := x.m; letI := x.u; LinearMap.compr₂ (LinearMap.compl₂ x.f x.g) x.g = LinearMap.compl₂ (LinearMap.compr₂ x.f x.g) x.g
noncomputable abbrev JQBilinearCompositionLaw1 (x : JQBilinearCompositionInput) : Prop := letI := x.r; letI := x.m; letI := x.u; LinearMap.compr₂ₛₗ x.f x.g = LinearMap.compr₂ x.f x.g
end
section
open CategoryTheory
structure JQReindexedCompositionData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  I : Type
  J : Type
  g : I → J
  f : M →ₗ[R] M
/-- Linear reindexing diagram. -/
noncomputable abbrev JQReindexedCompositionInput : Type 1 :=
  JQReindexedCompositionData
noncomputable abbrev JQReindexedCompositionLaw0 (x : JQReindexedCompositionInput) : Prop := letI := x.r; letI := x.m; letI := x.u; (LinearMap.compLeft x.f x.I).comp (LinearMap.funLeft x.R x.M x.g) = (LinearMap.funLeft x.R x.M x.g).comp (LinearMap.compLeft x.f x.J)
end
section
open CategoryTheory
structure JQMulHomEvaluationData where
  A : Type
  B : Type
  [a : Mul A]
  [b : Mul B]
  f : A →ₙ* B
  v : A
/-- Marked multiplicative magma homomorphism. -/
noncomputable abbrev JQMulHomEvaluationInput : Type 1 :=
  JQMulHomEvaluationData
noncomputable abbrev JQMulHomEvaluationLaw0 (x : JQMulHomEvaluationInput) : Prop := letI := x.a; letI := x.b; x.f x.v ∈ MulHom.srange x.f
noncomputable abbrev JQMulHomEvaluationLaw1 (x : JQMulHomEvaluationInput) : Prop := letI := x.a; letI := x.b; (MulHomClass.toMulHom x.f) (MulHom.id x.A x.v) = x.f x.v
end
section
open CategoryTheory
structure JQAddHomEvaluationData where
  A : Type
  B : Type
  [a : Add A]
  [b : Add B]
  f : A →ₙ+ B
  v : A
/-- Marked additive magma homomorphism. -/
noncomputable abbrev JQAddHomEvaluationInput : Type 1 :=
  JQAddHomEvaluationData
noncomputable abbrev JQAddHomEvaluationLaw0 (x : JQAddHomEvaluationInput) : Prop := letI := x.a; letI := x.b; x.f x.v ∈ AddHom.srange x.f
noncomputable abbrev JQAddHomEvaluationLaw1 (x : JQAddHomEvaluationInput) : Prop := letI := x.a; letI := x.b; (AddHomClass.toAddHom x.f) (AddHom.id x.A x.v) = x.f x.v
end
section
open CategoryTheory
structure JQNonUnitalAlgHomSplittingData where
  R : Type
  [r : CommRing R]
  A : Type
  [a : Ring A]
  [u : Algebra R A]
  v : A
/-- Marked nonunital algebra product. -/
noncomputable abbrev JQNonUnitalAlgHomSplittingInput : Type 1 :=
  JQNonUnitalAlgHomSplittingData
noncomputable abbrev JQNonUnitalAlgHomSplittingLaw0 (x : JQNonUnitalAlgHomSplittingInput) : Prop := letI := x.r; letI := x.a; letI := x.u; NonUnitalAlgHom.fst x.R x.A x.A (NonUnitalAlgHom.inl x.R x.A x.A x.v) = NonUnitalAlgHom.id x.R x.A x.v
noncomputable abbrev JQNonUnitalAlgHomSplittingLaw1 (x : JQNonUnitalAlgHomSplittingInput) : Prop := letI := x.r; letI := x.a; letI := x.u; NonUnitalAlgHom.snd x.R x.A x.A (NonUnitalAlgHom.inr x.R x.A x.A x.v) = NonUnitalAlgHom.id x.R x.A x.v
end
section
open CategoryTheory
structure JQNonUnitalStarAlgHomSplittingData where
  R : Type
  [r : CommRing R]
  A : Type
  [a : Ring A]
  [u : Algebra R A]
  [s : StarRing A]
  v : A
/-- Marked nonunital star algebra product. -/
noncomputable abbrev JQNonUnitalStarAlgHomSplittingInput : Type 1 :=
  JQNonUnitalStarAlgHomSplittingData
noncomputable abbrev JQNonUnitalStarAlgHomSplittingLaw0 (x : JQNonUnitalStarAlgHomSplittingInput) : Prop := letI := x.r; letI := x.a; letI := x.u; letI := x.s; NonUnitalStarAlgHom.fst x.R x.A x.A (NonUnitalStarAlgHom.inl x.R x.A x.A x.v) = NonUnitalStarAlgHom.id x.R x.A x.v
noncomputable abbrev JQNonUnitalStarAlgHomSplittingLaw1 (x : JQNonUnitalStarAlgHomSplittingInput) : Prop := letI := x.r; letI := x.a; letI := x.u; letI := x.s; NonUnitalStarAlgHom.snd x.R x.A x.A (NonUnitalStarAlgHom.inr x.R x.A x.A x.v) = NonUnitalStarAlgHom.id x.R x.A x.v
end
section
open CategoryTheory
structure JQOneHomInfinityMapsData where
  A : Type
  B : Type
  C : Type
  [a : One A]
  [b : One B]
  [c : One C]
  f : OneHom A B
  g : OneHom B C
  v : A
/-- Composable one preserving pair. -/
noncomputable abbrev JQOneHomInfinityMapsInput : Type 1 :=
  JQOneHomInfinityMapsData
noncomputable abbrev JQOneHomInfinityMapsLaw0 (x : JQOneHomInfinityMapsInput) : Prop := letI := x.a; letI := x.b; letI := x.c; OneHom.withTopMap (OneHom.comp x.g x.f) (x.v : WithTop x.A) = OneHom.comp (OneHom.withTopMap x.g) (OneHom.withTopMap x.f) (x.v : WithTop x.A)
noncomputable abbrev JQOneHomInfinityMapsLaw1 (x : JQOneHomInfinityMapsInput) : Prop := letI := x.a; letI := x.b; letI := x.c; OneHom.withBotMap (OneHom.comp x.g x.f) (x.v : WithBot x.A) = OneHom.comp (OneHom.withBotMap x.g) (OneHom.withBotMap x.f) (x.v : WithBot x.A)
end
section
open CategoryTheory
structure JQZeroHomInfinityMapsData where
  A : Type
  B : Type
  C : Type
  [a : Zero A]
  [b : Zero B]
  [c : Zero C]
  f : ZeroHom A B
  g : ZeroHom B C
  v : A
/-- Composable zero preserving pair. -/
noncomputable abbrev JQZeroHomInfinityMapsInput : Type 1 :=
  JQZeroHomInfinityMapsData
noncomputable abbrev JQZeroHomInfinityMapsLaw0 (x : JQZeroHomInfinityMapsInput) : Prop := letI := x.a; letI := x.b; letI := x.c; ZeroHom.withTopMap (ZeroHom.comp x.g x.f) (x.v : WithTop x.A) = ZeroHom.comp (ZeroHom.withTopMap x.g) (ZeroHom.withTopMap x.f) (x.v : WithTop x.A)
noncomputable abbrev JQZeroHomInfinityMapsLaw1 (x : JQZeroHomInfinityMapsInput) : Prop := letI := x.a; letI := x.b; letI := x.c; ZeroHom.withBotMap (ZeroHom.comp x.g x.f) (x.v : WithBot x.A) = ZeroHom.comp (ZeroHom.withBotMap x.g) (ZeroHom.withBotMap x.f) (x.v : WithBot x.A)
end
section
open CategoryTheory
structure JQNonunitalRingImagesData where
  A : Type
  B : Type
  [a : Ring A]
  [b : Ring B]
  f : A →ₙ+* B
  v : A
/-- Marked nonunital ring homomorphism. -/
noncomputable abbrev JQNonunitalRingImagesInput : Type 1 :=
  JQNonunitalRingImagesData
noncomputable abbrev JQNonunitalRingImagesLaw0 (x : JQNonunitalRingImagesInput) : Prop := letI := x.a; letI := x.b; x.f x.v ∈ NonUnitalRingHom.range x.f
noncomputable abbrev JQNonunitalRingImagesLaw1 (x : JQNonunitalRingImagesInput) : Prop := letI := x.a; letI := x.b; x.f x.v ∈ NonUnitalRingHom.srange x.f
noncomputable abbrev JQNonunitalRingImagesLaw2 (x : JQNonunitalRingImagesInput) : Prop := letI := x.a; letI := x.b; NonUnitalRingHomClass.toNonUnitalRingHom x.f (NonUnitalRingHom.id x.A x.v) = x.f x.v
end
section
open CategoryTheory
structure JQNonunitalImagesData where
  R : Type
  [r : CommRing R]
  A : Type
  [a : Ring A]
  [u : Algebra R A]
  f : A →ₙₐ[R] A
  v : A
/-- Nonunital algebra evaluation pair. -/
noncomputable abbrev JQNonunitalImagesInput : Type 1 :=
  JQNonunitalImagesData
noncomputable abbrev JQNonunitalImagesLaw0 (x : JQNonunitalImagesInput) : Prop := letI := x.r; letI := x.a; letI := x.u; (NonUnitalAlgHom.rangeRestrict x.f x.v).val = NonUnitalAlgHom.toMulHom x.f x.v
noncomputable abbrev JQNonunitalImagesLaw1 (x : JQNonunitalImagesInput) : Prop := letI := x.r; letI := x.a; letI := x.u; NonUnitalAlgHom.codRestrict x.f (NonUnitalAlgHom.range x.f) (fun u => ⟨u,rfl⟩) x.v = NonUnitalAlgHom.rangeRestrict x.f x.v
noncomputable abbrev JQNonunitalImagesLaw2 (x : JQNonunitalImagesInput) : Prop := letI := x.r; letI := x.a; letI := x.u; NonUnitalAlgHom.comp (NonUnitalAlgHom.fst x.R x.A x.A) (NonUnitalAlgHom.prod x.f x.f) x.v = x.f x.v
end
section
open CategoryTheory
structure JQStarImageMapsData where
  R : Type
  [r : CommRing R]
  A : Type
  [a : Ring A]
  [u : Algebra R A]
  [s : StarRing R]
  [t : StarRing A]
  [m : StarModule R A]
  f : A →⋆ₐ[R] A
  v : A
/-- Star algebra evaluation pair. -/
noncomputable abbrev JQStarImageMapsInput : Type 1 :=
  JQStarImageMapsData
noncomputable abbrev JQStarImageMapsLaw0 (x : JQStarImageMapsInput) : Prop := letI := x.r; letI := x.a; letI := x.u; letI := x.s; letI := x.t; letI := x.m; StarAlgHom.comp x.f (StarAlgHom.id x.R x.A) x.v = x.f x.v
noncomputable abbrev JQStarImageMapsLaw1 (x : JQStarImageMapsInput) : Prop := letI := x.r; letI := x.a; letI := x.u; letI := x.s; letI := x.t; letI := x.m; x.f x.v ∈ StarAlgHom.range x.f
end
section
open CategoryTheory
structure JQAdditiveExtensionsData where
  A : Type
  B : Type
  [a : AddMonoid A]
  [b : AddMonoid B]
  e : A ≃+ B
  v : A
/-- Marked additive equivalence. -/
noncomputable abbrev JQAdditiveExtensionsInput : Type 1 :=
  JQAdditiveExtensionsData
noncomputable abbrev JQAdditiveExtensionsLaw0 (x : JQAdditiveExtensionsInput) : Prop := letI := x.a; letI := x.b; AddEquiv.withTopCongr x.e (WithTop.addHom x.v) = AddMonoidHom.withTopMap x.e.toAddMonoidHom (x.v : WithTop x.A)
noncomputable abbrev JQAdditiveExtensionsLaw1 (x : JQAdditiveExtensionsInput) : Prop := letI := x.a; letI := x.b; AddHom.withTopMap x.e.toAddHom (x.v : WithTop x.A) = WithTop.addHom (x.e x.v)
noncomputable abbrev JQAdditiveExtensionsLaw2 (x : JQAdditiveExtensionsInput) : Prop := letI := x.a; letI := x.b; AddEquiv.withBotCongr x.e (WithBot.addHom x.v) = AddMonoidHom.withBotMap x.e.toAddMonoidHom (x.v : WithBot x.A)
noncomputable abbrev JQAdditiveExtensionsLaw3 (x : JQAdditiveExtensionsInput) : Prop := letI := x.a; letI := x.b; AddHom.withBotMap x.e.toAddHom (x.v : WithBot x.A) = WithBot.addHom (x.e x.v)
end
section
open CategoryTheory
structure JQAffinePairProjectionData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  P : Type
  [p : AddTorsor M P]
  f : P →ᵃ[R] P
  g : P →ᵃ[R] P
  v : P
/-- Marked affine endomorphism pair. -/
noncomputable abbrev JQAffinePairProjectionInput : Type 1 :=
  JQAffinePairProjectionData
noncomputable abbrev JQAffinePairProjectionLaw0 (x : JQAffinePairProjectionInput) : Prop := letI := x.r; letI := x.m; letI := x.u; letI := x.p; let z := AffineMap.prod x.f x.g x.v; (AffineMap.fst (k := x.R) z, AffineMap.snd (k := x.R) z) = (x.f x.v,x.g x.v)
noncomputable abbrev JQAffinePairProjectionLaw1 (x : JQAffinePairProjectionInput) : Prop := letI := x.r; letI := x.m; letI := x.u; letI := x.p; AffineMap.prodMap x.f x.g (x.v,x.v) = AffineMap.prod x.f x.g x.v
noncomputable abbrev JQAffinePairProjectionLaw2 (x : JQAffinePairProjectionInput) : Prop := letI := x.r; letI := x.m; letI := x.u; letI := x.p; ∀ y : x.P, AffineMap.prod (AffineMap.id x.R x.P) (AffineMap.const x.R x.P x.v) y = (y,x.v)
end
section
open CategoryTheory
structure JQAffineIndexedProjectionData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  P : Type
  [p : AddTorsor M P]
  I : Type
  i : I
  f : I → P →ᵃ[R] P
  v : P
/-- Pointed affine map family. -/
noncomputable abbrev JQAffineIndexedProjectionInput : Type 1 :=
  JQAffineIndexedProjectionData
noncomputable abbrev JQAffineIndexedProjectionLaw0 (x : JQAffineIndexedProjectionInput) : Prop := letI := x.r; letI := x.m; letI := x.u; letI := x.p; AffineMap.proj (k := x.R) (P := fun _ : x.I => x.P) x.i (AffineMap.pi x.f x.v) = x.f x.i x.v
end
section
open CategoryTheory
structure JQAbsoluteValueForgettingData where
  A : Type
  [a : Ring A]
  [n : Nontrivial A]
  B : Type
  [b : CommRing B]
  [d : IsDomain B]
  [o : LinearOrder B]
  f : AbsoluteValue A B
  v : A
/-- Marked absolute value. -/
noncomputable abbrev JQAbsoluteValueForgettingInput : Type 1 :=
  JQAbsoluteValueForgettingData
noncomputable abbrev JQAbsoluteValueForgettingLaw0 (x : JQAbsoluteValueForgettingInput) : Prop := letI := x.a; letI := x.n; letI := x.b; letI := x.d; letI := x.o; AbsoluteValue.toMonoidHom x.f x.v = AbsoluteValue.toMonoidWithZeroHom x.f x.v
end
section
open CategoryTheory
structure JQSemiringExtensionMapsData where
  A : Type
  [a : Semiring A]
  [p : PartialOrder A]
  [c : CanonicallyOrderedAdd A]
  [d : DecidableEq A]
  [n : Nontrivial A]
  f : A →+* A
  h : Function.Injective f
  v : A
/-- Semiring extension evaluation pair. -/
noncomputable abbrev JQSemiringExtensionMapsInput : Type 1 :=
  JQSemiringExtensionMapsData
noncomputable abbrev JQSemiringExtensionMapsLaw0 (x : JQSemiringExtensionMapsInput) : Prop := letI := x.a; letI := x.p; letI := x.c; letI := x.d; letI := x.n; RingHom.withTopMap x.f x.h (x.v : WithTop x.A) = MonoidWithZeroHom.withTopMap x.f.toMonoidWithZeroHom x.h (x.v : WithTop x.A)
noncomputable abbrev JQSemiringExtensionMapsLaw1 (x : JQSemiringExtensionMapsInput) : Prop := letI := x.a; letI := x.p; letI := x.c; letI := x.d; letI := x.n; RingHom.withBotMap x.f x.h (x.v : WithBot x.A) = MonoidWithZeroHom.withBotMap x.f.toMonoidWithZeroHom x.h (x.v : WithBot x.A)
end
section
open CategoryTheory
structure JQEndomorphismCompositesData where
  A : Type
  [a : MonoidWithZero A]
  f : A →*₀ A
  g : A →*₀ A
  v : A
/-- Marked monoid endomorphism pair. -/
noncomputable abbrev JQEndomorphismCompositesInput : Type 1 :=
  JQEndomorphismCompositesData
noncomputable abbrev JQEndomorphismCompositesLaw0 (x : JQEndomorphismCompositesInput) : Prop := letI := x.a; MonoidWithZeroHom.comp x.f x.g x.v = x.f (x.g x.v)
end
section
open CategoryTheory
structure JQCoefficientEvaluationsData where
  R : Type
  [r : CommRing R]
  I : Type
  p : MvPolynomial I R
  e : I →₀ ℕ
/-- Marked polynomial coefficient. -/
noncomputable abbrev JQCoefficientEvaluationsInput : Type 1 :=
  JQCoefficientEvaluationsData
noncomputable abbrev JQCoefficientEvaluationsLaw0 (x : JQCoefficientEvaluationsInput) : Prop := letI := x.r; MvPolynomial.coeffAddMonoidHom x.e x.p = MvPolynomial.lcoeff x.R x.e x.p
noncomputable abbrev JQCoefficientEvaluationsLaw1 (x : JQCoefficientEvaluationsInput) : Prop := letI := x.r; (MvPolynomial.basisMonomials x.I x.R).repr x.p x.e = MvPolynomial.lcoeff x.R x.e x.p
end
section
open CategoryTheory
structure JQVariableSplittingsData where
  R : Type
  [r : CommRing R]
  I : Type
  J : Type
  p : MvPolynomial (I ⊕ J) R
/-- Bipartite polynomial. -/
noncomputable abbrev JQVariableSplittingsInput : Type 1 :=
  JQVariableSplittingsData
noncomputable abbrev JQVariableSplittingsLaw0 (x : JQVariableSplittingsInput) : Prop := letI := x.r; MvPolynomial.sumAlgEquiv x.R x.I x.J x.p = MvPolynomial.sumRingEquiv x.R x.I x.J x.p
noncomputable abbrev JQVariableSplittingsLaw1 (x : JQVariableSplittingsInput) : Prop := letI := x.r; let e := MvPolynomial.commAlgEquiv x.R x.I x.J; let y := MvPolynomial.sumAlgEquiv x.R x.I x.J x.p; e.symm (e y) = y
end
section
open CategoryTheory
structure JQPolynomialConstantsData where
  R : Type
  [r : CommRing R]
  I : Type
  [e : IsEmpty I]
  p : MvPolynomial I R
/-- Variable free polynomial presentation. -/
noncomputable abbrev JQPolynomialConstantsInput : Type 1 :=
  JQPolynomialConstantsData
noncomputable abbrev JQPolynomialConstantsLaw0 (x : JQPolynomialConstantsInput) : Prop := letI := x.r; letI := x.e; MvPolynomial.isEmptyRingEquiv x.R x.I x.p = MvPolynomial.isEmptyAlgEquiv x.R x.I x.p
end
section
open CategoryTheory
structure JQPolynomialSubstitutionData where
  R : Type
  [r : CommRing R]
  A : Type
  [a : CommRing A]
  [u : Algebra R A]
  p : Polynomial R
  t : A
/-- Univariate substitution diagram. -/
noncomputable abbrev JQPolynomialSubstitutionInput : Type 1 :=
  JQPolynomialSubstitutionData
noncomputable abbrev JQPolynomialSubstitutionLaw0 (x : JQPolynomialSubstitutionInput) : Prop := letI := x.r; letI := x.a; letI := x.u; Polynomial.evalRingHom x.t (Polynomial.mapAlg x.R x.A x.p) = Polynomial.aevalTower (Algebra.ofId x.R x.A) x.t x.p
noncomputable abbrev JQPolynomialSubstitutionLaw1 (x : JQPolynomialSubstitutionInput) : Prop := letI := x.r; letI := x.a; letI := x.u; Polynomial.mapAlg x.R x.A x.p = Polynomial.mapAlgHom (Algebra.ofId x.R x.A) x.p
end
section
open CategoryTheory
structure JQPolynomialMapPairingData where
  R : Type
  [r : CommRing R]
  A : Type
  [a : CommRing A]
  [u : Algebra R A]
  I : Type
  e : A ≃ₐ[R] A
  p : MvPolynomial I A
/-- Polynomial coefficient automorphism. -/
noncomputable abbrev JQPolynomialMapPairingInput : Type 1 :=
  JQPolynomialMapPairingData
noncomputable abbrev JQPolynomialMapPairingLaw0 (x : JQPolynomialMapPairingInput) : Prop := letI := x.r; letI := x.a; letI := x.u; MvPolynomial.mapAlgEquiv x.I x.e x.p = MvPolynomial.mapEquiv x.I x.e.toRingEquiv x.p
noncomputable abbrev JQPolynomialMapPairingLaw1 (x : JQPolynomialMapPairingInput) : Prop := letI := x.r; letI := x.a; letI := x.u; MvPolynomial.mapAlgEquiv x.I x.e x.p = MvPolynomial.mapAlgHom x.e.toAlgHom x.p
end
section
open CategoryTheory
structure JQPolynomialPointEvaluationData where
  R : Type
  [r : CommRing R]
  I : Type
  p : MvPolynomial I R
  t : I → R
/-- Marked polynomial evaluation. -/
noncomputable abbrev JQPolynomialPointEvaluationInput : Type 1 :=
  JQPolynomialPointEvaluationData
noncomputable abbrev JQPolynomialPointEvaluationLaw0 (x : JQPolynomialPointEvaluationInput) : Prop := letI := x.r; MvPolynomial.evalₗ x.R x.I x.p x.t = MvPolynomial.aevalTower (AlgHom.id x.R x.R) x.t x.p
end
section
open CategoryTheory
structure JQMonomialEvaluationData where
  R : Type
  [r : CommRing R]
  I : Type
  e : I →₀ ℕ
/-- Monic multivariate monomial. -/
noncomputable abbrev JQMonomialEvaluationInput : Type 1 :=
  JQMonomialEvaluationData
noncomputable abbrev JQMonomialEvaluationLaw0 (x : JQMonomialEvaluationInput) : Prop := letI := x.r; MvPolynomial.monomialOneHom x.R x.I (Multiplicative.ofAdd x.e) = MvPolynomial.monomial x.e (1 : x.R)
end
section
open CategoryTheory
structure JQPolynomialPermutationData where
  R : Type
  [r : CommRing R]
  I : Type
  J : Type
  e : I ≃ J
  t : J → R
/-- Renamed polynomial point. -/
noncomputable abbrev JQPolynomialPermutationInput : Type 1 :=
  JQPolynomialPermutationData
noncomputable abbrev JQPolynomialPermutationLaw0 (x : JQPolynomialPermutationInput) : Prop := letI := x.r; let f := MvPolynomial.comapEquiv (MvPolynomial.renameEquiv x.R x.e); f.symm (f x.t) = x.t
end
section
open CategoryTheory
structure JQSplitFamilyData where
  R : Type
  [r : CommRing R]
  A : Type
  [a : Ring A]
  [u : Algebra R A]
  I : Type
  J : Type
  f : I ⊕ J → A
/-- Split algebra tuple. -/
noncomputable abbrev JQSplitFamilyInput : Type 1 :=
  JQSplitFamilyData
noncomputable abbrev JQSplitFamilyLaw0 (x : JQSplitFamilyInput) : Prop := letI := x.r; letI := x.a; letI := x.u; AlgEquiv.sumArrowEquivProdArrow x.I x.J x.R x.A x.f = RingEquiv.sumArrowEquivProdArrow x.I x.J x.A x.f
noncomputable abbrev JQSplitFamilyLaw1 (x : JQSplitFamilyInput) : Prop := letI := x.r; letI := x.a; letI := x.u; LinearEquiv.sumArrowLequivProdArrow x.I x.J x.R x.A x.f = AlgEquiv.sumArrowEquivProdArrow x.I x.J x.R x.A x.f
noncomputable abbrev JQSplitFamilyLaw2 (x : JQSplitFamilyInput) : Prop := letI := x.r; letI := x.a; letI := x.u; LinearEquiv.sumPiEquivProdPi x.R x.I x.J (fun _ => x.A) x.f = LinearEquiv.sumArrowLequivProdArrow x.I x.J x.R x.A x.f
end
section
open CategoryTheory
structure JQPointwiseDualData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  I : Type
  f : I → Module.Dual R M
  v : I → M
  i : I
/-- Tuple of dual pairings. -/
noncomputable abbrev JQPointwiseDualInput : Type 1 :=
  JQPointwiseDualData
noncomputable abbrev JQPointwiseDualLaw0 (x : JQPointwiseDualInput) : Prop := letI := x.r; letI := x.m; letI := x.u; LinearMap.piApply (V := fun _ : x.I => x.M) (R := x.R) x.f x.v x.i = x.f x.i (x.v x.i)
end
section
open CategoryTheory
structure JQShearData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  f : Module.Dual R M
  v : M
  t : M
/-- Rank one perturbation of the identity. -/
noncomputable abbrev JQShearInput : Type 1 :=
  JQShearData
noncomputable abbrev JQShearLaw0 (x : JQShearInput) : Prop := letI := x.r; letI := x.m; letI := x.u; LinearMap.transvection x.f x.v x.t = x.t + x.f x.t • x.v
end
section
open CategoryTheory
structure JQNonunitalAdjunctionData where
  A : Type
  B : Type
  [a : Ring A]
  [b : Ring B]
  f : A →ₙ+* B
  S : NonUnitalSubring A
  T : NonUnitalSubring B
/-- Nonunital ring image diagram. -/
noncomputable abbrev JQNonunitalAdjunctionInput : Type 1 :=
  JQNonunitalAdjunctionData
noncomputable abbrev JQNonunitalAdjunctionLaw0 (x : JQNonunitalAdjunctionInput) : Prop := letI := x.a; letI := x.b; NonUnitalSubring.map x.f x.S ≤ x.T ↔ x.S ≤ NonUnitalSubring.comap x.f x.T
noncomputable abbrev JQNonunitalAdjunctionLaw1 (x : JQNonunitalAdjunctionInput) : Prop := letI := x.a; letI := x.b; NonUnitalSubsemiring.map x.f x.S.toNonUnitalSubsemiring ≤ x.T.toNonUnitalSubsemiring ↔ x.S.toNonUnitalSubsemiring ≤ NonUnitalSubsemiring.comap x.f x.T.toNonUnitalSubsemiring
end
section
open CategoryTheory
structure JQAlternatingFamiliesData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  I : Type
  f : AlternatingMap R M M I
  g : AlternatingMap R M M I
  v : I → M
  S : Submodule R M
  h : ∀ w, f w ∈ S
/-- Alternating evaluation diagram. -/
noncomputable abbrev JQAlternatingFamiliesInput : Type 1 :=
  JQAlternatingFamiliesData
noncomputable abbrev JQAlternatingFamiliesLaw0 (x : JQAlternatingFamiliesInput) : Prop := letI := x.r; letI := x.m; letI := x.u; AlternatingMap.prod x.f x.g x.v = (x.f x.v,x.g x.v)
noncomputable abbrev JQAlternatingFamiliesLaw1 (x : JQAlternatingFamiliesInput) : Prop := letI := x.r; letI := x.m; letI := x.u; (AlternatingMap.codRestrict x.f x.S x.h x.v).val = x.f x.v
noncomputable abbrev JQAlternatingFamiliesLaw2 (x : JQAlternatingFamiliesInput) : Prop := letI := x.r; letI := x.m; letI := x.u; AlternatingMap.pi (N := fun _ : Bool => x.M) (fun b => if b then x.f else x.g) x.v true = x.f x.v
end
section
open CategoryTheory
structure JQAlgebraInclusionsData where
  R : Type
  [r : CommRing R]
  A : Type
  [a : Ring A]
  [u : Algebra R A]
  S : NonUnitalSubalgebra R A
  T : NonUnitalSubalgebra R A
  h : S ≤ T
  v : S
/-- Nested nonunital subalgebra diagram. -/
noncomputable abbrev JQAlgebraInclusionsInput : Type 1 :=
  JQAlgebraInclusionsData
noncomputable abbrev JQAlgebraInclusionsLaw0 (x : JQAlgebraInclusionsInput) : Prop := letI := x.r; letI := x.a; letI := x.u; NonUnitalSubalgebraClass.subtype (R := x.R) x.T (NonUnitalSubalgebra.inclusion x.h x.v) = NonUnitalSubalgebraClass.subtype (R := x.R) x.S x.v
end
section
open CategoryTheory
structure JQRingProductProjectionData where
  R : Type
  S : Type
  [r : Ring R]
  [s : Ring S]
  I : Type
  f : I → R →+* S
  v : R
  i : I
/-- Ring product evaluation diagram. -/
noncomputable abbrev JQRingProductProjectionInput : Type 1 :=
  JQRingProductProjectionData
noncomputable abbrev JQRingProductProjectionLaw0 (x : JQRingProductProjectionInput) : Prop := letI := x.r; letI := x.s; RingHom.pi (f := fun _ : x.I => x.S) x.f x.v x.i = x.f x.i x.v
end
section
open CategoryTheory
structure JQLinearCombinationData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  I : Type
  [i : Fintype I]
  f : I → M
  v : I → R
  g : M →ₗ[R] M
/-- Finite linear combination diagram. -/
noncomputable abbrev JQLinearCombinationInput : Type 1 :=
  JQLinearCombinationData
noncomputable abbrev JQLinearCombinationLaw0 (x : JQLinearCombinationInput) : Prop := letI := x.r; letI := x.m; letI := x.u; letI := x.i; Fintype.linearCombination x.R x.f x.v = ∑ i, x.v i • x.f i
noncomputable abbrev JQLinearCombinationLaw1 (x : JQLinearCombinationInput) : Prop := letI := x.r; letI := x.m; letI := x.u; letI := x.i; LinearMap.lcomp x.R x.M (Fintype.linearCombination x.R x.f) x.g x.v = x.g (Fintype.linearCombination x.R x.f x.v)
end
section
open CategoryTheory
structure JQBilinearImageData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  f : M →ₗ[R] M →ₗ[R] M
  S : Submodule R M
  T : Submodule R M
  v : S
  w : T
/-- Bilinear submodule image diagram. -/
noncomputable abbrev JQBilinearImageInput : Type 1 :=
  JQBilinearImageData
noncomputable abbrev JQBilinearImageLaw0 (x : JQBilinearImageInput) : Prop := letI := x.r; letI := x.m; letI := x.u; x.f x.v x.w ∈ Submodule.map₂ x.f x.S x.T
end
section
open CategoryTheory
structure JQAdditiveScalesData where
  M : Type
  [m : AddCommGroup M]
  v : M
  n : ℕ
  z : ℤ
/-- Pair of integer and natural multiples. -/
noncomputable abbrev JQAdditiveScalesInput : Type 1 :=
  JQAdditiveScalesData
noncomputable abbrev JQAdditiveScalesLaw0 (x : JQAdditiveScalesInput) : Prop := letI := x.m; nsmulAddMonoidHom x.n x.v = DistribSMul.toLinearMap ℤ x.M x.n x.v
noncomputable abbrev JQAdditiveScalesLaw1 (x : JQAdditiveScalesInput) : Prop := letI := x.m; zsmulAddGroupHom x.z x.v = DistribSMul.toLinearMap ℤ x.M x.z x.v
end
section
open CategoryTheory
structure JQUnitLiftData where
  A : Type
  B : Type
  [a : Monoid A]
  [b : Monoid B]
  f : A →* B
  h : ∀ t, IsUnit (f t)
  v : Aˣ
/-- Multiplicative unit lifting diagram. -/
noncomputable abbrev JQUnitLiftInput : Type 1 :=
  JQUnitLiftData
noncomputable abbrev JQUnitLiftLaw0 (x : JQUnitLiftInput) : Prop := letI := x.a; letI := x.b; IsUnit.liftRight x.f x.h x.v = Units.map x.f x.v
end
section
open CategoryTheory
structure JQAddUnitLiftData where
  A : Type
  B : Type
  [a : AddMonoid A]
  [b : AddMonoid B]
  f : A →+ B
  h : ∀ t, IsAddUnit (f t)
  v : AddUnits A
/-- Additive unit lifting diagram. -/
noncomputable abbrev JQAddUnitLiftInput : Type 1 :=
  JQAddUnitLiftData
noncomputable abbrev JQAddUnitLiftLaw0 (x : JQAddUnitLiftInput) : Prop := letI := x.a; letI := x.b; IsAddUnit.liftRight x.f x.h x.v = AddUnits.map x.f x.v
end
section
open CategoryTheory
structure JQPowerCoordinateData where
  A : Type
  [a : CommGroup A]
  I : Type
  [e : DecidableEq I]
  i : I
  v : A
  n : ℤ
/-- Single coordinate power diagram. -/
noncomputable abbrev JQPowerCoordinateInput : Type 1 :=
  JQPowerCoordinateData
noncomputable abbrev JQPowerCoordinateLaw0 (x : JQPowerCoordinateInput) : Prop := letI := x.a; letI := x.e; MonoidHom.mulSingle (fun _ : x.I => x.A) x.i (zpowGroupHom x.n x.v) = zpowGroupHom x.n (MonoidHom.mulSingle (fun _ : x.I => x.A) x.i x.v)
end
section
open CategoryTheory
structure JQScalarRestrictionData where
  R : Type
  A : Type
  B : Type
  [r : CommRing R]
  [a : CommRing A]
  [b : CommRing B]
  [u : Algebra R A]
  [v : Algebra R B]
  [w : Algebra A B]
  [t : IsScalarTower R A B]
  f : B →ₐ[R] B
  y : A
/-- Algebra tower evaluation diagram. -/
noncomputable abbrev JQScalarRestrictionInput : Type 1 :=
  JQScalarRestrictionData
noncomputable abbrev JQScalarRestrictionLaw0 (x : JQScalarRestrictionInput) : Prop := letI := x.r; letI := x.a; letI := x.b; letI := x.u; letI := x.v; letI := x.w; letI := x.t; AlgHom.domRestrict x.A x.f x.y = x.f (algebraMap x.A x.B x.y)
end
section
open CategoryTheory
structure JQStarRangeData where
  R : Type
  [r : CommRing R]
  A : Type
  [a : Ring A]
  [u : Algebra R A]
  [s : Star A]
  f : A →⋆ₙₐ[R] A
  v : A
/-- Nonunital star algebra evaluation diagram. -/
noncomputable abbrev JQStarRangeInput : Type 1 :=
  JQStarRangeData
noncomputable abbrev JQStarRangeLaw0 (x : JQStarRangeInput) : Prop := letI := x.r; letI := x.a; letI := x.u; letI := x.s; NonUnitalStarSubalgebraClass.subtype (R := x.R) x.f.range (NonUnitalStarAlgHom.rangeRestrict x.f x.v) = x.f x.v
end
section
open CategoryTheory
structure JQStarSubimageData where
  R : Type
  [r : CommRing R]
  A : Type
  [a : Ring A]
  [u : Algebra R A]
  [s : StarRing R]
  [t : StarRing A]
  [v : StarModule R A]
  f : A →⋆ₐ[R] A
  S : StarSubalgebra R A
  y : S
/-- Star subalgebra image diagram. -/
noncomputable abbrev JQStarSubimageInput : Type 1 :=
  JQStarSubimageData
noncomputable abbrev JQStarSubimageLaw0 (x : JQStarSubimageInput) : Prop := letI := x.r; letI := x.a; letI := x.u; letI := x.s; letI := x.t; letI := x.v; x.f x.y ∈ StarSubalgebra.map x.f x.S
end
section
open CategoryTheory
structure JQDerivationCompositionData where
  R : Type
  [r : CommRing R]
  A : Type
  [a : CommRing A]
  [u : Algebra R A]
  d : Derivation R A A
  f : A →ₗ[A] A
  v : A
/-- Derivation postcomposition diagram. -/
noncomputable abbrev JQDerivationCompositionInput : Type 1 :=
  JQDerivationCompositionData
noncomputable abbrev JQDerivationCompositionLaw0 (x : JQDerivationCompositionInput) : Prop := letI := x.r; letI := x.a; letI := x.u; Derivation.llcomp (R := x.R) x.f x.d x.v = x.f (x.d x.v)
noncomputable abbrev JQDerivationCompositionLaw1 (x : JQDerivationCompositionInput) : Prop := letI := x.r; letI := x.a; letI := x.u; Derivation.restrictScalars ℤ x.d x.v = x.d x.v
end
/-- one element from each of two preorders -/
abbrev JBSumTagOrder : Type _ := Σ A B : Type, Σ _a : Preorder A, Σ _b : Preorder B, A × B
noncomputable abbrev JBSumTagOrderProperty (x : JBSumTagOrder) : Prop := by
  rcases x with ⟨A,B,h,i,a,b⟩
  exact letI := h; letI := i; (Sum.inlₗ a : A ⊕ₗ B) < Sum.inrₗ b
/-- one permutation on each of two types -/
abbrev JBBlockPermutation : Type _ := Σ A B : Type, Equiv.Perm A × Equiv.Perm B
noncomputable abbrev JBBlockPermutationProperty (x : JBBlockPermutation) : Prop := by
  rcases x with ⟨A,B,f,g⟩
  exact ∀ a b, Equiv.Perm.sumCongr f g (Sum.inl a) = Sum.inl (f a) ∧ Equiv.Perm.sumCongr f g (Sum.inr b) = Sum.inr (g b)
/-- a map on each summand -/
abbrev JBSeparateSumMaps : Type _ := Σ A B C D : Type, (A → B) × (C → D)
noncomputable abbrev JBSeparateSumMapsProperty (x : JBSeparateSumMaps) : Prop := by
  rcases x with ⟨A,B,C,D,f,g⟩
  exact ∀ z : A ⊕ C, Computation.rmap g (Computation.lmap f z) = Sum.map f g z
/-- two binary operations with finite sets of outputs -/
abbrev JBCrossSumEmpty : Type _ := Σ A B : Type, (A → A → Finset A) × (B → B → Finset B)
noncomputable abbrev JBCrossSumEmptyProperty (x : JBCrossSumEmpty) : Prop := by
  rcases x with ⟨A,B,f,g⟩
  exact ∀ a b, Finset.sumLift₂ f g (Sum.inl a) (Sum.inr b) = ∅ ∧ Finset.sumLift₂ f g (Sum.inr b) (Sum.inl a) = ∅
/-- two binary operations with finite outputs and two cross terms -/
abbrev JBCrossSumLex : Type _ := Σ A B : Type, (A → A → Finset A) × (B → B → Finset B) × (A → B → Finset A) × (A → B → Finset B)
noncomputable abbrev JBCrossSumLexProperty (x : JBCrossSumLex) : Prop := by
  rcases x with ⟨A,B,f,g,h,i⟩
  exact ∀ a b, Finset.sumLexLift f g h i (Sum.inl a) (Sum.inr b) = (h a b).disjSum (i a b) ∧ Finset.sumLexLift f g h i (Sum.inr b) (Sum.inl a) = ∅
/-- a finite set of tagged elements -/
abbrev JBFiniteBlockParts : Type _ := Σ A B : Type, Finset (A ⊕ B)
noncomputable abbrev JBFiniteBlockPartsProperty (x : JBFiniteBlockParts) : Prop := by
  rcases x with ⟨A,B,s⟩
  exact (Finset.sumEquiv s).1.disjSum (Finset.sumEquiv s).2 = s
/-- a multiplicative character with values in a commutative monoid with zero -/
abbrev JBCharacterUnitAction : Type _ := Σ R S : Type, Σ _r : CommMonoid R, Σ _s : CommMonoidWithZero S, MulChar R S
noncomputable abbrev JBCharacterUnitActionProperty (x : JBCharacterUnitAction) : Prop := by
  rcases x with ⟨R,S,h,i,f⟩
  exact letI := h; letI := i; ∀ u : Rˣ, (f.toUnitHom u : S) = f u
/-- a multiplicative character between commutative monoids with zero with nontrivial source -/
abbrev JBCharacterZeroAction : Type _ := Σ R S : Type, Σ _r : CommMonoidWithZero R, Σ _s : CommMonoidWithZero S, PLift (Nontrivial R) × MulChar R S
noncomputable abbrev JBCharacterZeroActionProperty (x : JBCharacterZeroAction) : Prop := by
  rcases x with ⟨R,S,h,i,⟨j⟩,f⟩
  exact letI := h; letI := i; letI := j; ∀ x, f.toMonoidWithZeroHom x = f x
/-- a submonoid and a multiplicative character of the ambient commutative monoid -/
abbrev JBCharacterDomainAction : Type _ := Σ R S : Type, Σ _r : CommMonoid R, Σ _s : CommMonoidWithZero S, Submonoid R × MulChar R S
noncomputable abbrev JBCharacterDomainActionProperty (x : JBCharacterDomainAction) : Prop := by
  rcases x with ⟨R,S,h,i,T,f⟩
  exact letI := h; letI := i; MulChar.domRestrictHom T S f = MulChar.domRestrict T f
/-- a division ring of characteristic zero -/
abbrev JBRationalFieldEmbedding : Type _ := Σ R : Type, Σ _r : DivisionRing R, PLift (CharZero R)
noncomputable abbrev JBRationalFieldEmbeddingProperty (x : JBRationalFieldEmbedding) : Prop := by
  rcases x with ⟨R,h,⟨z⟩⟩
  exact letI := h; letI := z; Function.Injective (Rat.castHom R)
/-- a rational linear map and a matrix over its domain -/
abbrev JBEntrywiseMapAction : Type _ := Σ A B I J : Type, Σ _a : AddCommGroup A, Σ _b : AddCommGroup B, Σ _m : Module ℚ A, Σ _n : Module ℚ B, (A →ₗ[ℚ] B) × Matrix I J A
noncomputable abbrev JBEntrywiseMapActionProperty (x : JBEntrywiseMapAction) : Prop := by
  rcases x with ⟨A,B,I,J,h,i,m,n,f,X⟩
  exact letI := h; letI := i; letI := m; letI := n; ∀ u v, LinearMap.mapMatrix f X u v = f (X u v)
/-- two homomorphisms of additive commutative monoids -/
abbrev JBUnderlyingAdditiveAction : Type _ := Σ A B : Type, Σ _a : AddCommMonoid A, Σ _b : AddCommMonoid B, (A →+ B) × (A →+ B)
noncomputable abbrev JBUnderlyingAdditiveActionProperty (x : JBUnderlyingAdditiveAction) : Prop := by
  rcases x with ⟨A,B,h,i,f,g⟩
  exact letI := h; letI := i; letI : IsZeroApply (A →+ B) A B := ⟨fun _ => rfl⟩; letI : IsAddApply (A →+ B) A B := ⟨fun _ _ _ => rfl⟩; ∀ x, FunLike.coeAddMonoidHom (A →+ B) A B (f+g) x = f x + g x
/-- a subgraph in which each vertex has exactly one neighbour -/
abbrev JBMatchingEdgeSurjection : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ M : G.Subgraph, PLift M.IsMatching
noncomputable abbrev JBMatchingEdgeSurjectionProperty (x : JBMatchingEdgeSurjection) : Prop := by
  rcases x with ⟨V,G,M,⟨h⟩⟩
  exact Function.Surjective (SimpleGraph.Subgraph.IsMatching.toEdge h)
/-- a graph and two sets giving a bipartition -/
abbrev JBBipartiteEdgesInto : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ s t : Set V, PLift (G.IsBipartiteWith s t)
noncomputable abbrev JBBipartiteEdgesIntoProperty (x : JBBipartiteEdgesInto) : Prop := by
  rcases x with ⟨V,G,s,t,⟨h⟩⟩
  exact letI := Classical.propDecidable; Function.Injective (SimpleGraph.IsBipartiteWith.edgeSetEmbeddingCompleteBipartiteGraph h)
/-- a point of a type with decidable equality -/
abbrev JBDistinguishedFixedPoint : Type _ := Σ A : Type, Σ _d : DecidableEq A, A
noncomputable abbrev JBDistinguishedFixedPointProperty (x : JBDistinguishedFixedPoint) : Prop := by
  rcases x with ⟨A,d,a⟩
  exact letI := d; Function.Bijective (derangements.atMostOneFixedPointEquivSum_derangements a)
/-- a subset of a finite linearly ordered type -/
abbrev JBFiniteComplementEnumeration : Type _ := Σ A : Type, Σ _h : LinearOrder A, Σ _i : Fintype A, Finset A
noncomputable abbrev JBFiniteComplementEnumerationProperty (x : JBFiniteComplementEnumeration) : Prop := by
  rcases x with ⟨A,h,i,s⟩
  exact letI := h; letI := i; Function.Bijective (finSumEquivOfFinset (s := s) rfl rfl)
/-- two sets and a decidable predicate true on the first and false on the second -/
abbrev JBSeparatedSetUnion : Type _ := Σ A : Type, Σ s t : Set A, Σ p : A → Prop, DecidablePred p × PLift (∀ x ∈ s, p x) × PLift (∀ x ∈ t, ¬p x)
noncomputable abbrev JBSeparatedSetUnionProperty (x : JBSeparatedSetUnion) : Prop := by
  rcases x with ⟨A,s,t,p,d,⟨h⟩,⟨i⟩⟩
  exact letI := d; Function.Bijective (Equiv.Set.union' p h i)
/-- an unordered pair both of whose entries satisfy a predicate -/
abbrev JBPairSubtypeLift : Type _ := Σ A : Type, Σ P : A → Prop, Σ z : Sym2 A, PLift (∀ a ∈ z, P a)
noncomputable abbrev JBPairSubtypeLiftProperty (x : JBPairSubtypeLift) : Prop := by
  rcases x with ⟨A,P,z,⟨h⟩⟩
  exact (Sym2.attachWith z h).map Subtype.val = z
/-- a symmetric relation on a type -/
abbrev JBPairRelationRecovery : Type _ := Σ A : Type, {r : A → A → Prop // Std.Symm r}
noncomputable abbrev JBPairRelationRecoveryProperty (x : JBPairRelationRecovery) : Prop := by
  rcases x with ⟨A,r,h⟩
  exact Sym2.toRelOrderEmbedding A (Sym2.fromRelOrderIso A ⟨r,h⟩) = r
/-- a map sending related elements of a symmetric relation to equal values -/
abbrev JBPairFiberEquivalence : Type _ := Σ A B : Type, Σ r : A → A → Prop, Σ f : A → B, PLift (Std.Symm r) × PLift (r ≤ Setoid.ker f)
noncomputable abbrev JBPairFiberEquivalenceProperty (x : JBPairFiberEquivalence) : Prop := by
  rcases x with ⟨A,B,r,f,⟨h⟩,⟨i⟩⟩
  exact Function.Bijective (Equiv.sigmaFiberFromRel h i)
/-- a function symmetric on arguments related by a symmetric relation -/
abbrev JBRelationPairValue : Type _ := Σ A B : Type, Σ r : A → A → Prop, Σ _s : PLift (Std.Symm r), {f : A → A → B // ∀ a b, r a b → f a b = f b a}
noncomputable abbrev JBRelationPairValueProperty (x : JBRelationPairValue) : Prop := by
  rcases x with ⟨A,B,r,⟨h⟩,f,t⟩
  exact ∀ a b (u : r a b), Sym2.fromRelNdrec (sym := h) (Sym2.mk a b) u (fun x y _ => f x y) t = f a b
/-- a dependent evaluation rule respecting exchange of the two arguments -/
abbrev JBSymmetricPairDependent : Type _ := Σ A : Type, Σ B : Sym2 A → Type, {f : ∀ a b : A, B (Sym2.mk a b) // ∀ a b, HEq (f a b) (f b a)}
noncomputable abbrev JBSymmetricPairDependentProperty (x : JBSymmetricPairDependent) : Prop := by
  rcases x with ⟨A,B,f,h⟩
  exact ∀ a b : A, Sym2.hrec (motive := B) f h (Sym2.mk a b) = f a b
/-- a relabeling of free variables with new slots and a specified number of old bound slots -/
abbrev JBBoundVariableOffset : Type _ := Σ A B : Type, Σ n _k : ℕ, (A → B ⊕ Fin n)
noncomputable abbrev JBBoundVariableOffsetProperty (x : JBBoundVariableOffset) : Prop := by
  rcases x with ⟨A,B,n,k,g⟩
  exact ∀ i : Fin k, FirstOrder.Language.BoundedFormula.relabelAux g k (Sum.inr i) = Sum.inr (Fin.natAdd n i)
/-- a dependent evaluation rule respecting transport between equivalent representatives -/
abbrev JBPairTransport : Type _ := Σ A : Type, Σ B : Sym2 A → Type, {f : ∀ a b : A, B (Sym2.mk a b) // ∀ a b c d (e : Sym2.Rel A (a,b) (c,d)), Eq.ndrec (motive := B) (f a b) (Sym2.sound e) = f c d}
noncomputable abbrev JBPairTransportProperty (x : JBPairTransport) : Prop := by
  rcases x with ⟨A,B,f,h⟩
  exact ∀ a b : A, Sym2.rec (motive := B) f h (Sym2.mk a b) = f a b
/-- a dependent evaluation rule respecting transport between equivalent representatives -/
abbrev JBPairTransportOn : Type _ := Σ A : Type, Σ B : Sym2 A → Type, {f : ∀ a b : A, B (Sym2.mk a b) // ∀ a b c d (e : Sym2.Rel A (a,b) (c,d)), Eq.ndrec (motive := B) (f a b) (Sym2.sound e) = f c d}
noncomputable abbrev JBPairTransportOnProperty (x : JBPairTransportOn) : Prop := by
  rcases x with ⟨A,B,f,h⟩
  exact ∀ a b : A, Sym2.recOn (motive := B) (Sym2.mk a b) f h = f a b
/-- a representative rule whose target admits at most one value at each unordered pair -/
abbrev JBPairUniqueEvaluation : Type _ := Σ A : Type, Σ B : Sym2 A → Type, PLift (∀ a b : A, Subsingleton (B (Sym2.mk a b))) × (∀ a b : A, B (Sym2.mk a b))
noncomputable abbrev JBPairUniqueEvaluationProperty (x : JBPairUniqueEvaluation) : Prop := by
  rcases x with ⟨A,B,⟨h⟩,f⟩
  exact letI := h; ∀ a b : A, Sym2.recOnSubsingleton (motive := B) (Sym2.mk a b) f = f a b
/-- an ordered type equipped with its meet operation -/
abbrev JBCanonicalMeetLaw : Type _ := Σ A : Type, SemilatticeInf A
noncomputable abbrev JBCanonicalMeetLawProperty (x : JBCanonicalMeetLaw) : Prop := by
  rcases x with ⟨A,h⟩
  exact letI := h; ∀ (f : A → A → A) (l : ∀ x y, f x y ≤ x) (r : ∀ x y, f x y ≤ y) (u : ∀ a x y, a ≤ x → a ≤ y → a ≤ f x y) (x y : A), (SemilatticeInf.mk f l r u).inf x y = x ⊓ y
/-- an ordered type equipped with its join operation -/
abbrev JBCanonicalJoinLaw : Type _ := Σ A : Type, SemilatticeSup A
noncomputable abbrev JBCanonicalJoinLawProperty (x : JBCanonicalJoinLaw) : Prop := by
  rcases x with ⟨A,h⟩
  exact letI := h; ∀ (f : A → A → A) (l : ∀ x y, x ≤ f x y) (r : ∀ x y, y ≤ f x y) (u : ∀ x y a, x ≤ a → y ≤ a → f x y ≤ a) (x y : A), (SemilatticeSup.mk f l r u).sup x y = x ⊔ y
/-- an ordered type equipped with its lattice meet operation -/
abbrev JBCanonicalLatticeMeetLaw : Type _ := Σ A : Type, Lattice A
noncomputable abbrev JBCanonicalLatticeMeetLawProperty (x : JBCanonicalLatticeMeetLaw) : Prop := by
  rcases x with ⟨A,h⟩
  exact letI := h; ∀ (f : A → A → A) (l : ∀ x y, f x y ≤ x) (r : ∀ x y, f x y ≤ y) (u : ∀ a x y, a ≤ x → a ≤ y → a ≤ f x y) (x y : A), (Lattice.mk f l r u).inf x y = x ⊓ y
/-- an ordered type admitting the infimum of every subset -/
abbrev JBCanonicalInfOperation : Type _ := Σ A : Type, CompleteSemilatticeInf A
noncomputable abbrev JBCanonicalInfOperationProperty (x : JBCanonicalInfOperation) : Prop := by
  rcases x with ⟨A,h⟩
  exact letI := h; ∀ (f : Set A → A) (u : ∀ s, IsGLB s (f s)) (s : Set A), (@CompleteSemilatticeInf.mk A _ (InfSet.mk f) u).sInf s = sInf s
/-- an ordered type admitting the supremum of every subset -/
abbrev JBCanonicalSupOperation : Type _ := Σ A : Type, CompleteSemilatticeSup A
noncomputable abbrev JBCanonicalSupOperationProperty (x : JBCanonicalSupOperation) : Prop := by
  rcases x with ⟨A,h⟩
  exact letI := h; ∀ (f : Set A → A) (u : ∀ s, IsLUB s (f s)) (s : Set A), (@CompleteSemilatticeSup.mk A _ (SupSet.mk f) u).sSup s = sSup s
/-- a partial order equipped with greatest and least elements -/
abbrev JBCanonicalBoundsPair : Type _ := Σ A : Type, Σ _a : PartialOrder A, BoundedOrder A
noncomputable abbrev JBCanonicalBoundsPairProperty (x : JBCanonicalBoundsPair) : Prop := by
  rcases x with ⟨A,h,i⟩
  exact letI := h; letI := i; ∀ (a b : A) (u : ∀ x, x ≤ b) (l : ∀ x, a ≤ x), let s := @BoundedOrder.mk A _ (@OrderTop.mk A _ (Top.mk b) u) (@OrderBot.mk A _ (Bot.mk a) l); s.bot = i.bot ∧ s.top = i.top
/-- a subset of a type -/
abbrev JBPrincipalFilterPresentation : Type _ := Σ A : Type, Set A
noncomputable abbrev JBPrincipalFilterPresentationProperty (x : JBPrincipalFilterPresentation) : Prop := by
  rcases x with ⟨A,s⟩
  exact Filter.mk {u | s ⊆ u} (Set.subset_univ s) (fun h k => Set.Subset.trans h k) (fun h k => Set.subset_inter h k) = Filter.principal s
/-- a single set used as a filter basis -/
abbrev JBSingletonFilterBasis : Type _ := Σ A : Type, Set A
noncomputable abbrev JBSingletonFilterBasisProperty (x : JBSingletonFilterBasis) : Prop := by
  rcases x with ⟨A,s⟩
  exact let b := FilterBasis.mk ({s} : Set (Set A)) (Set.singleton_nonempty s) (by intro x y hx hy; rw [Set.mem_singleton_iff] at hx hy; subst x; subst y; exact ⟨s,rfl,Set.subset_inter (Set.Subset.refl s) (Set.Subset.refl s)⟩); (Filter.CountableFilterBasis.mk b (Set.countable_singleton s)).toFilterBasis.filter = Filter.principal s
/-- a domain proposition and a rule giving a value when it holds -/
abbrev JBPartialSpecification : Type _ := Σ A : Type, Σ P : Prop, (P → A)
noncomputable abbrev JBPartialSpecificationProperty (x : JBPartialSpecification) : Prop := by
  rcases x with ⟨A,P,f⟩
  exact ∀ h : P, (Part.mk P f).get h = f h
/-- a type of shapes and the family of positions of each shape -/
abbrev JBPolynomialShapes : Type _ := Σ A : Type, A → Type
noncomputable abbrev JBPolynomialShapesProperty (x : JBPolynomialShapes) : Prop := by
  rcases x with ⟨A,B⟩
  exact ∀ X : Type, (PFunctor.mk A B).Obj X = (Σ a : A, B a → X)
/-- a list of positive natural numbers -/
abbrev JBCompositionPermutation : Type _ := {l : List ℕ // ∀ i ∈ l, 0 < i}
noncomputable abbrev JBCompositionPermutationProperty (x : JBCompositionPermutation) : Prop := by
  rcases x with ⟨l,h⟩
  exact (Composition.mk l (fun {i} => h i) rfl).blocks = l
/-- a multiset of positive natural numbers -/
abbrev JBPartitionPermutation : Type _ := {m : Multiset ℕ // ∀ i ∈ m, 0 < i}
noncomputable abbrev JBPartitionPermutationProperty (x : JBPartitionPermutation) : Prop := by
  rcases x with ⟨m,h⟩
  exact (Nat.Partition.mk m (fun {i} => h i) rfl).parts = m
/-- a finite lower set in the product order on pairs of natural numbers -/
abbrev JBYoungDiagramCells : Type _ := {s : Finset (ℕ × ℕ) // IsLowerSet (s : Set (ℕ × ℕ))}
noncomputable abbrev JBYoungDiagramCellsProperty (x : JBYoungDiagramCells) : Prop := by
  rcases x with ⟨s,h⟩
  exact (YoungDiagram.mk s h).cells = s
/-- a relation on a vertex type -/
abbrev JBDirectedGraphPresentation : Type _ := Σ V : Type, V → V → Prop
noncomputable abbrev JBDirectedGraphPresentationProperty (x : JBDirectedGraphPresentation) : Prop := by
  rcases x with ⟨V,r⟩
  exact ∀ x y, (Digraph.mk r).Adj x y ↔ r x y
/-- a set of vertices -/
abbrev JBFullHypergraph : Type _ := Σ V : Type, Set V
noncomputable abbrev JBFullHypergraphProperty (x : JBFullHypergraph) : Prop := by
  rcases x with ⟨V,s⟩
  exact ∀ e : Set V, e ∈ (Hypergraph.mk s {u | u ⊆ s} (fun {_} h => h)).edgeSet ↔ e ⊆ s
/-- a simple graph on a given vertex type -/
abbrev JBSpanningSubgraphIdentity : Type _ := Σ V : Type, SimpleGraph V
noncomputable abbrev JBSpanningSubgraphIdentityProperty (x : JBSpanningSubgraphIdentity) : Prop := by
  rcases x with ⟨V,G⟩
  exact (SimpleGraph.Subgraph.mk (G := G) Set.univ G.Adj (fun h => h) (fun _ => Set.mem_univ _) G.symm) = ⊤
section
open CategoryTheory
structure JQRingPullbackData where
  A : Type
  B : Type
  C : Type
  [a : Ring A]
  [b : Ring B]
  [c : Ring C]
  f : A →+* C
  g : B →+* C
  v : A
  w : B
/-- Ring pullback test pair. -/
noncomputable abbrev JQRingPullbackInput : Type 1 :=
  JQRingPullbackData
noncomputable abbrev JQRingPullbackLaw0 (x : JQRingPullbackInput) : Prop := letI := x.a; letI := x.b; letI := x.c; (x.v,x.w) ∈ RingHom.pullback x.f x.g ↔ x.f x.v = x.g x.w
end
section
open CategoryTheory
structure JQFiniteHomData where
  R : Type
  A : Type
  B : Type
  [r : CommRing R]
  [a : CommRing A]
  [b : CommRing B]
  [u : Algebra R A]
  [v : Algebra R B]
  f : A →ₐ[R] B
/-- Commutative algebra finiteness diagram. -/
noncomputable abbrev JQFiniteHomInput : Type 1 :=
  JQFiniteHomData
noncomputable abbrev JQFiniteHomLaw0 (x : JQFiniteHomInput) : Prop := letI := x.r; letI := x.a; letI := x.b; letI := x.u; letI := x.v; AlgHom.Finite x.f ↔ RingHom.Finite x.f.toRingHom
end
section
open CategoryTheory
structure JQLieIdealImageData where
  R : Type
  A : Type
  B : Type
  [r : CommRing R]
  [a : LieRing A]
  [b : LieRing B]
  [u : LieAlgebra R A]
  [v : LieAlgebra R B]
  f : A →ₗ⁅R⁆ B
  y : A
/-- Lie ideal image diagram. -/
noncomputable abbrev JQLieIdealImageInput : Type 1 :=
  JQLieIdealImageData
noncomputable abbrev JQLieIdealImageLaw0 (x : JQLieIdealImageInput) : Prop := letI := x.r; letI := x.a; letI := x.b; letI := x.u; letI := x.v; x.f x.y ∈ LieHom.idealRange x.f
end
section
open CategoryTheory
structure JQCommutingImagesData where
  M : Type
  N : Type
  P : Type
  [m : Monoid M]
  [n : Monoid N]
  [p : Monoid P]
  f : M →* P
  g : N →* P
  h : ∀ a b, Commute (f a) (g b)
  v : M
  w : N
/-- Commuting monoid image diagram. -/
noncomputable abbrev JQCommutingImagesInput : Type 1 :=
  JQCommutingImagesData
noncomputable abbrev JQCommutingImagesLaw0 (x : JQCommutingImagesInput) : Prop := letI := x.m; letI := x.n; letI := x.p; MonoidHom.noncommCoprod x.f x.g x.h (x.v,x.w) = x.g x.w * x.f x.v
end
section
open CategoryTheory
structure JQAffineRestrictionData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  f : M →ᵃ[R] M
  S : AffineSubspace R M
  T : AffineSubspace R M
  [s : Nonempty S]
  [t : Nonempty T]
  h : AffineSubspace.map f S ≤ T
  v : S
/-- Affine restriction evaluation diagram. -/
noncomputable abbrev JQAffineRestrictionInput : Type 1 :=
  JQAffineRestrictionData
noncomputable abbrev JQAffineRestrictionLaw0 (x : JQAffineRestrictionInput) : Prop := letI := x.r; letI := x.m; letI := x.u; letI := x.s; letI := x.t; (AffineMap.restrict x.f x.h x.v).val = x.f x.v
end
section
open CategoryTheory
structure JQFiniteSupportSplitData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  I : Type
  J : Type
  f : I ⊕ J →₀ M
  i : I
  j : J
/-- Split finitely supported tuple. -/
noncomputable abbrev JQFiniteSupportSplitInput : Type 1 :=
  JQFiniteSupportSplitData
noncomputable abbrev JQFiniteSupportSplitLaw0 (x : JQFiniteSupportSplitInput) : Prop := letI := x.r; letI := x.m; letI := x.u; (Finsupp.sumFinsuppLEquivProdFinsupp x.R x.f).1 x.i = x.f (Sum.inl x.i)
noncomputable abbrev JQFiniteSupportSplitLaw1 (x : JQFiniteSupportSplitInput) : Prop := letI := x.r; letI := x.m; letI := x.u; (Finsupp.sumFinsuppLEquivProdFinsupp x.R x.f).2 x.j = x.f (Sum.inr x.j)
end
section
open CategoryTheory
structure JQPolynomialDegreesData where
  R : Type
  [r : CommRing R]
  [n : Nontrivial R]
  [z : NoZeroDivisors R]
  p : Polynomial R
  q : Polynomial R
/-- Polynomial degree product diagram. -/
noncomputable abbrev JQPolynomialDegreesInput : Type 1 :=
  JQPolynomialDegreesData
noncomputable abbrev JQPolynomialDegreesLaw0 (x : JQPolynomialDegreesInput) : Prop := letI := x.r; letI := x.n; letI := x.z; (Polynomial.degreeMonoidHom (x.p * x.q)).toAdd = x.p.degree + x.q.degree
end
section
open CategoryTheory
structure JQSuccessorVariablesData where
  R : Type
  [r : CommRing R]
  n : ℕ
  j : Fin n
/-- Polynomial variable separation diagram. -/
noncomputable abbrev JQSuccessorVariablesInput : Type 1 :=
  JQSuccessorVariablesData
noncomputable abbrev JQSuccessorVariablesLaw0 (x : JQSuccessorVariablesInput) : Prop := letI := x.r; MvPolynomial.finSuccEquiv x.R x.n (MvPolynomial.X 0) = Polynomial.X
noncomputable abbrev JQSuccessorVariablesLaw1 (x : JQSuccessorVariablesInput) : Prop := letI := x.r; MvPolynomial.finSuccEquiv x.R x.n (MvPolynomial.X x.j.succ) = Polynomial.C (MvPolynomial.X x.j)
end
section
open CategoryTheory
structure JQPolynomialVariablesData where
  A : Type
  [a : CommRing A]
  I : Type
  i : I
  f : MvPolynomial I ℤ →+* A
/-- Integer polynomial assignment diagram. -/
noncomputable abbrev JQPolynomialVariablesInput : Type 1 :=
  JQPolynomialVariablesData
noncomputable abbrev JQPolynomialVariablesLaw0 (x : JQPolynomialVariablesInput) : Prop := letI := x.a; MvPolynomial.homEquiv x.f x.i = x.f (MvPolynomial.X x.i)
end
section
open CategoryTheory
structure JQStarProjectionData where
  R : Type
  [r : CommRing R]
  A : Type
  [a : Ring A]
  [u : Algebra R A]
  [s : Star A]
  I : Type
  i : I
  v : I → A
/-- Star algebra product evaluation diagram. -/
noncomputable abbrev JQStarProjectionInput : Type 1 :=
  JQStarProjectionData
noncomputable abbrev JQStarProjectionLaw0 (x : JQStarProjectionInput) : Prop := letI := x.r; letI := x.a; letI := x.u; letI := x.s; Pi.evalNonUnitalStarAlgHom x.R (fun _ : x.I => x.A) x.i x.v = x.v x.i
end
section
open CategoryTheory
structure JQCounitData where
  R : Type
  [r : CommRing R]
  A : Type
  [a : CommRing A]
  [u : Algebra R A]
  v : A
/-- Algebra generator evaluation pair. -/
noncomputable abbrev JQCounitInput : Type 1 :=
  JQCounitData
noncomputable abbrev JQCounitLaw0 (x : JQCounitInput) : Prop := letI := x.r; letI := x.a; letI := x.u; MvPolynomial.ACounit x.R x.A (MvPolynomial.X x.v) = x.v
end
section
open CategoryTheory
structure JQSymmetricRenamingData where
  R : Type
  [r : CommRing R]
  I : Type
  J : Type
  e : I ≃ J
  p : MvPolynomial.symmetricSubalgebra I R
/-- Symmetric polynomial renaming diagram. -/
noncomputable abbrev JQSymmetricRenamingInput : Type 1 :=
  JQSymmetricRenamingData
noncomputable abbrev JQSymmetricRenamingLaw0 (x : JQSymmetricRenamingInput) : Prop := letI := x.r; (MvPolynomial.renameSymmetricSubalgebra x.e x.p).val = MvPolynomial.rename x.e x.p.val
end
section
open CategoryTheory
structure JQSupportedVariablesData where
  R : Type
  [r : CommRing R]
  I : Type
  S : Set I
  i : S
/-- Supported polynomial variable diagram. -/
noncomputable abbrev JQSupportedVariablesInput : Type 1 :=
  JQSupportedVariablesData
noncomputable abbrev JQSupportedVariablesLaw0 (x : JQSupportedVariablesInput) : Prop := letI := x.r; ((MvPolynomial.supportedEquivMvPolynomial x.S).symm (MvPolynomial.X x.i : MvPolynomial x.S x.R)).val = MvPolynomial.X x.i.val
end
section
open CategoryTheory
structure JQIdealDegreeData where
  R : Type
  [r : CommRing R]
  I : Ideal (Polynomial R)
  n : WithBot ℕ
  p : Polynomial R
/-- Polynomial ideal degree test. -/
noncomputable abbrev JQIdealDegreeInput : Type 1 :=
  JQIdealDegreeData
noncomputable abbrev JQIdealDegreeLaw0 (x : JQIdealDegreeInput) : Prop := letI := x.r; x.p ∈ Ideal.degreeLE x.I x.n ↔ x.p.degree ≤ x.n ∧ x.p ∈ x.I
end
section
open CategoryTheory
structure JQSupportedMonomialsData where
  R : Type
  [r : CommRing R]
  I : Type
  S : Set (I →₀ ℕ)
  i : S
  p : MvPolynomial.restrictSupport R S
/-- Restricted monomial coordinate diagram. -/
noncomputable abbrev JQSupportedMonomialsInput : Type 1 :=
  JQSupportedMonomialsData
noncomputable abbrev JQSupportedMonomialsLaw0 (x : JQSupportedMonomialsInput) : Prop := letI := x.r; (MvPolynomial.basisRestrictSupport x.R x.S).repr x.p x.i = MvPolynomial.lcoeff x.R x.i.val x.p.val
end
section
open CategoryTheory
structure JQSingleVariableData where
  R : Type
  [r : CommRing R]
  I : Type
  [h : Unique I]
  i : I
/-- Singleton polynomial variable diagram. -/
noncomputable abbrev JQSingleVariableInput : Type 1 :=
  JQSingleVariableData
noncomputable abbrev JQSingleVariableLaw0 (x : JQSingleVariableInput) : Prop := letI := x.r; letI := x.h; MvPolynomial.uniqueAlgEquiv x.R x.I (MvPolynomial.X x.i) = Polynomial.X
end
section
open CategoryTheory
structure JQSumExtensionsData where
  R : Type
  [r : CommRing R]
  I : Type
  J : Type
  f : I → R
  g : J → R
/-- Pair of complementary zero extensions. -/
noncomputable abbrev JQSumExtensionsInput : Type 1 :=
  JQSumExtensionsData
noncomputable abbrev JQSumExtensionsLaw0 (x : JQSumExtensionsInput) : Prop := letI := x.r; (Sum.elimZeroRight (κ := x.J) x.f + Sum.elimZeroLeft (κ := x.I) x.g) = Sum.elim x.f x.g
end
section
open CategoryTheory
structure JQNonunitalScalarExtensionData where
  R : Type
  [r : CommRing R]
  S : Type
  A : Type
  [s : CommRing S]
  [a : Ring A]
  [u : Algebra R S]
  [v : Algebra S A]
  [w : Algebra R A]
  [t : IsScalarTower R S A]
  [e : Star A]
  f : A →⋆ₙₐ[S] A
  y : A
/-- Nonunital star scalar restriction diagram. -/
noncomputable abbrev JQNonunitalScalarExtensionInput : Type 1 :=
  JQNonunitalScalarExtensionData
noncomputable abbrev JQNonunitalScalarExtensionLaw0 (x : JQNonunitalScalarExtensionInput) : Prop := letI := x.r; letI := x.s; letI := x.a; letI := x.u; letI := x.v; letI := x.w; letI := x.t; letI := x.e; NonUnitalStarAlgHom.restrictScalars x.R x.f x.y = NonUnitalAlgHom.restrictScalars x.R x.f.toNonUnitalAlgHom x.y
end
section
open CategoryTheory
structure JQNonunitalInverseData where
  R : Type
  [r : CommRing R]
  A : Type
  [a : Ring A]
  [u : Algebra R A]
  f : A →ₙₐ[R] A
  g : A → A
  h : Function.LeftInverse g f
  k : Function.RightInverse g f
  v : A
/-- Nonunital algebra inverse diagram. -/
noncomputable abbrev JQNonunitalInverseInput : Type 1 :=
  JQNonunitalInverseData
noncomputable abbrev JQNonunitalInverseLaw0 (x : JQNonunitalInverseInput) : Prop := letI := x.r; letI := x.a; letI := x.u; NonUnitalAlgHom.inverse x.f x.g x.h x.k (x.f x.v) = x.v
end
section
open CategoryTheory
structure JQRingTriangleData where
  A : Type
  B : Type
  C : Type
  [a : Ring A]
  [b : Ring B]
  [c : Ring C]
  f : A →+* B
  g : B →+* C
  h : A →+* C
/-- Ring comparison triangle. -/
noncomputable abbrev JQRingTriangleInput : Type 1 :=
  JQRingTriangleData
noncomputable abbrev JQRingTriangleLaw0 (x : JQRingTriangleInput) : Prop := letI := x.a; letI := x.b; letI := x.c; RingHomCompTriple x.f x.g x.h ↔ MonoidHom.CompTriple x.f.toMonoidHom x.g.toMonoidHom x.h.toMonoidHom
noncomputable abbrev JQRingTriangleLaw1 (x : JQRingTriangleInput) : Prop := letI := x.a; letI := x.b; letI := x.c; RingHomSurjective x.h ↔ ∀ z, ∃ y, x.h y = z
end
section
open CategoryTheory
structure JQAffineReconstructionData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  f : M → M
  g : M →ₗ[R] M
  p : M
  h : ∀ q, f q = g (q - p) + f p
  v : M
/-- Affine reconstruction diagram. -/
noncomputable abbrev JQAffineReconstructionInput : Type 1 :=
  JQAffineReconstructionData
noncomputable abbrev JQAffineReconstructionLaw0 (x : JQAffineReconstructionInput) : Prop := letI := x.r; letI := x.m; letI := x.u; AffineMap.mk' x.f x.g x.p x.h x.v = x.g (x.v - x.p) + x.f x.p
end
section
open CategoryTheory
structure JQLeibnizConstructionData where
  R : Type
  [r : CommRing R]
  A : Type
  [a : CommRing A]
  [u : Algebra R A]
  d : A →ₗ[R] A
  h : ∀ a b, d (a * b) = a • d b + b • d a
/-- Leibniz derivation diagram. -/
noncomputable abbrev JQLeibnizConstructionInput : Type 1 :=
  JQLeibnizConstructionData
noncomputable abbrev JQLeibnizConstructionLaw0 (x : JQLeibnizConstructionInput) : Prop := letI := x.r; letI := x.a; letI := x.u; Derivation.mk' x.d x.h 1 = 0
end
section
open CategoryTheory
structure JQWeightedDegreesData where
  R : Type
  [r : CommRing R]
  I : Type
  w : I → ℕ
  p : MvPolynomial I R
  n : ℕ
/-- Weighted polynomial component diagram. -/
noncomputable abbrev JQWeightedDegreesInput : Type 1 :=
  JQWeightedDegreesData
noncomputable abbrev JQWeightedDegreesLaw0 (x : JQWeightedDegreesInput) : Prop := letI := x.r; MvPolynomial.weightedTotalDegree' x.w x.p = ⊥ ↔ x.p = 0
noncomputable abbrev JQWeightedDegreesLaw1 (x : JQWeightedDegreesInput) : Prop := letI := x.r; (MvPolynomial.decompose' x.R x.w x.p x.n).val = MvPolynomial.weightedHomogeneousComponent x.w x.n x.p
end
section
open CategoryTheory
structure JQQuotientVariablesData where
  R : Type
  [r : CommRing R]
  S : Ideal R
  I : Type
  i : I
/-- Polynomial quotient variable diagram. -/
noncomputable abbrev JQQuotientVariablesInput : Type 1 :=
  JQQuotientVariablesData
noncomputable abbrev JQQuotientVariablesLaw0 (x : JQQuotientVariablesInput) : Prop := letI := x.r; MvPolynomial.quotientEquivQuotientMvPolynomial x.S (MvPolynomial.X x.i) = Ideal.Quotient.mk (Ideal.map MvPolynomial.C x.S : Ideal (MvPolynomial x.I x.R)) (MvPolynomial.X x.i)
end
section
open CategoryTheory
structure JQGeneratorInversesData where
  R : Type
  [r : CommRing R]
  I : Type
  J : Type
  f : MvPolynomial I R →+* MvPolynomial J R
  g : MvPolynomial J R →+* MvPolynomial I R
  h : (f.comp g).comp MvPolynomial.C = MvPolynomial.C
  k : ∀ j, f (g (MvPolynomial.X j)) = MvPolynomial.X j
  l : (g.comp f).comp MvPolynomial.C = MvPolynomial.C
  m : ∀ i, g (f (MvPolynomial.X i)) = MvPolynomial.X i
  p : MvPolynomial I R
/-- Polynomial inverse generator diagram. -/
noncomputable abbrev JQGeneratorInversesInput : Type 1 :=
  JQGeneratorInversesData
noncomputable abbrev JQGeneratorInversesLaw0 (x : JQGeneratorInversesInput) : Prop := letI := x.r; x.g (MvPolynomial.mvPolynomialEquivMvPolynomial x.R x.I x.J x.R x.f x.g x.h x.k x.l x.m x.p) = x.p
end
section
open CategoryTheory
structure JQWittCoordinatesData : Type 1 where
  p : ℕ
  [h : Fact (Nat.Prime p)]
  n : ℕ
/-- Witt polynomial coordinate. -/
noncomputable abbrev JQWittCoordinatesInput : Type 1 :=
  JQWittCoordinatesData
noncomputable abbrev JQWittCoordinatesLaw0 (x : JQWittCoordinatesInput) : Prop := letI := x.h; (WittVector.wittPolyProdRemainder x.p (x.n + 1)).vars ⊆ Finset.product (Finset.univ : Finset (Fin 2)) (Finset.range (x.n + 1))
noncomputable abbrev JQWittCoordinatesLaw1 (x : JQWittCoordinatesInput) : Prop := letI := x.h; (WittVector.remainder x.p x.n).vars ⊆ Finset.product (Finset.univ : Finset (Fin 2)) (Finset.range (x.n + 1))
noncomputable abbrev JQWittCoordinatesLaw2 (x : JQWittCoordinatesInput) : Prop := letI := x.h; WittVector.frobeniusPoly x.p x.n = MvPolynomial.X x.n ^ x.p + MvPolynomial.C (x.p : ℤ) * WittVector.frobeniusPolyAux x.p x.n
end
section
open CategoryTheory
structure JQFiniteDifferencesData where
  A : Type
  [a : Sub A]
  [b : Bot A]
  v : A
  w : A
/-- Finite subtraction pair. -/
noncomputable abbrev JQFiniteDifferencesInput : Type 1 :=
  JQFiniteDifferencesData
noncomputable abbrev JQFiniteDifferencesLaw0 (x : JQFiniteDifferencesInput) : Prop := letI := x.a; letI := x.b; WithTop.sub (x.v : WithTop x.A) (x.w : WithTop x.A) = ((x.v - x.w : x.A) : WithTop x.A)
end
section
open CategoryTheory
structure JQMatrixPencilData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  L : Type
  [l : AddCommGroup L]
  [v : Module R L]
  I : Type
  J : Type
  [i : Fintype I]
  [j : Fintype J]
  [d : DecidableEq I]
  [e : DecidableEq J]
  b : Module.Basis I R L
  c : Module.Basis J R M
  f : L →ₗ[R] Module.End R M
  y : L
/-- Linear matrix pencil evaluation diagram. -/
noncomputable abbrev JQMatrixPencilInput : Type 1 :=
  JQMatrixPencilData
noncomputable abbrev JQMatrixPencilLaw0 (x : JQMatrixPencilInput) : Prop := letI := x.r; letI := x.m; letI := x.u; letI := x.l; letI := x.v; letI := x.i; letI := x.j; letI := x.d; letI := x.e; (LinearMap.polyCharpolyAux x.f x.b x.c).map (MvPolynomial.eval (x.b.repr x.y)) = (LinearMap.toMatrix x.c x.c (x.f x.y)).charpoly
end
section
open CategoryTheory
structure JQNormalizationShearData where
  K : Type
  [k : Field K]
  n : ℕ
  f : MvPolynomial (Fin (n + 1)) K
  c : K
/-- Noether normalization shear. -/
noncomputable abbrev JQNormalizationShearInput : Type 1 :=
  JQNormalizationShearData
noncomputable abbrev JQNormalizationShearLaw0 (x : JQNormalizationShearInput) : Prop := letI := x.k; NoetherNormalization.T1 x.f x.c (MvPolynomial.X 0) = MvPolynomial.X 0
end
section SectionRetractionIdentities
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3193QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  g : Y ⟶ X
  h : f ≫ g = 𝟙 X
abbrev JFNewCat3193QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3193QData C
open Classical in
noncomputable abbrev JFNewCat3193QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3193QInputOf C) : S.X ⟶ S.X := (SplitEpi.mk (f := S.g) S.f S.h).section_ ≫ (SplitMono.mk (f := S.f) S.g S.h).retraction
open Classical in
noncomputable abbrev JFNewCat3193QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3193QInputOf C) : S.X ⟶ S.X := 𝟙 S.X
end SectionRetractionIdentities
section DiagonalLiftTriangles
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3194QData (C : Type) [Leanify.Types.SmallCategory C] where
  A : C
  B : C
  X : C
  Y : C
  f : A ⟶ X
  i : A ⟶ B
  p : X ⟶ Y
  g : B ⟶ Y
  q : CommSq f i p g
  l : B ⟶ X
  u : i ≫ l = f
  v : l ≫ p = g
abbrev JFNewCat3194QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3194QData C
open Classical in
noncomputable abbrev JFNewCat3194QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3194QInputOf C) : S.A ⟶ S.X := S.i ≫ (CommSq.LiftStruct.mk (sq := S.q) S.l S.u S.v).l
open Classical in
noncomputable abbrev JFNewCat3194QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3194QInputOf C) : S.A ⟶ S.X := S.f
end DiagonalLiftTriangles
section FactorizationMapTriangles
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3195QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  A : Factorisation f
  B : Factorisation f
  t : A ⟶ B
abbrev JFNewCat3195QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3195QData C
open Classical in
noncomputable abbrev JFNewCat3195QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3195QInputOf C) : S.X ⟶ S.B.mid := let d := Factorisation.mk (f := S.f) S.A.mid S.A.ι S.A.π S.A.ι_π; d.ι ≫ (Factorisation.Hom.mk (d := d) (e := S.B) S.t.h S.t.ι_h S.t.h_π).h
open Classical in
noncomputable abbrev JFNewCat3195QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3195QInputOf C) : S.X ⟶ S.B.mid := S.B.ι
end FactorizationMapTriangles
section LimitAssemblyTriangle
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3196QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : D ⥤ C
  A : Cone F
  B : Cone F
  t : IsLimit A
  j : D
abbrev JFNewCat3196QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3196QData C
open Classical in
noncomputable abbrev JFNewCat3196QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3196QInputOf C) : (letI := S.d; S.B.pt ⟶ S.F.obj S.j) := letI := S.d; (IsLimit.mk (t := S.A) S.t.lift S.t.fac S.t.uniq).lift S.B ≫ S.A.π.app S.j
open Classical in
noncomputable abbrev JFNewCat3196QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3196QInputOf C) : (letI := S.d; S.B.pt ⟶ S.F.obj S.j) := letI := S.d; S.B.π.app S.j
end LimitAssemblyTriangle
section ColimitAssemblyTriangle
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3197QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : D ⥤ C
  A : Cocone F
  B : Cocone F
  t : IsColimit A
  j : D
abbrev JFNewCat3197QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3197QData C
open Classical in
noncomputable abbrev JFNewCat3197QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3197QInputOf C) : (letI := S.d; S.F.obj S.j ⟶ S.B.pt) := letI := S.d; S.A.ι.app S.j ≫ (IsColimit.mk (t := S.A) S.t.desc S.t.fac S.t.uniq).desc S.B
open Classical in
noncomputable abbrev JFNewCat3197QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3197QInputOf C) : (letI := S.d; S.F.obj S.j ⟶ S.B.pt) := letI := S.d; S.B.ι.app S.j
end ColimitAssemblyTriangle
section WeakUniversalTriangles
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3198QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : D ⥤ C
  A : Cone F
  B : Cone F
  t : IsWeakLimit A
  j : D
abbrev JFNewCat3198QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3198QData C
open Classical in
noncomputable abbrev JFNewCat3198QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3198QInputOf C) : (letI := S.d; S.B.pt ⟶ S.F.obj S.j) := letI := S.d; let w := WeakLimitCone.mk S.A (IsWeakLimit.mk (t := S.A) S.t.lift S.t.fac); w.isWeakLimit.lift S.B ≫ w.cone.π.app S.j
open Classical in
noncomputable abbrev JFNewCat3198QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3198QInputOf C) : (letI := S.d; S.B.pt ⟶ S.F.obj S.j) := letI := S.d; S.B.π.app S.j
end WeakUniversalTriangles
section BiproductionSection
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3199QData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : HasZeroMorphisms C]
  J : Type
  F : J → C
  B : Limits.Bicone F
  j : J
abbrev JFNewCat3199QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3199QData C
open Classical in
noncomputable abbrev JFNewCat3199QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3199QInputOf C) : S.F S.j ⟶ S.F S.j := letI := S.h; let b := Limits.Bicone.mk (F := S.F) S.B.pt S.B.π S.B.ι S.B.ι_π; b.ι S.j ≫ b.π S.j
open Classical in
noncomputable abbrev JFNewCat3199QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3199QInputOf C) : S.F S.j ⟶ S.F S.j := 𝟙 _
end BiproductionSection
section BiconeArrowProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3200QData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : HasZeroMorphisms C]
  J : Type
  F : J → C
  A : Limits.Bicone F
  B : Limits.Bicone F
  f : BiconeMorphism A B
  j : J
abbrev JFNewCat3200QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3200QData C
open Classical in
noncomputable abbrev JFNewCat3200QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3200QInputOf C) : (letI := S.h; S.A.pt ⟶ S.F S.j) := letI := S.h; (BiconeMorphism.mk (A := S.A) (B := S.B) S.f.hom S.f.wπ S.f.wι).hom ≫ S.B.π S.j
open Classical in
noncomputable abbrev JFNewCat3200QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3200QInputOf C) : (letI := S.h; S.A.pt ⟶ S.F S.j) := letI := S.h; S.A.π S.j
end BiconeArrowProjections
section BinaryBiconeArrowProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3201QData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : HasZeroMorphisms C]
  X : C
  Y : C
  A : BinaryBicone X Y
  B : BinaryBicone X Y
  f : BinaryBiconeMorphism A B
abbrev JFNewCat3201QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3201QData C
open Classical in
noncomputable abbrev JFNewCat3201QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3201QInputOf C) : (letI := S.h; S.A.pt ⟶ S.X) := letI := S.h; (BinaryBiconeMorphism.mk (A := S.A) (B := S.B) S.f.hom S.f.wfst S.f.wsnd S.f.winl S.f.winr).hom ≫ S.B.fst
open Classical in
noncomputable abbrev JFNewCat3201QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3201QInputOf C) : (letI := S.h; S.A.pt ⟶ S.X) := letI := S.h; S.A.fst
end BinaryBiconeArrowProjections
section BilimitSummandComparison
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3202QData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : HasZeroMorphisms C]
  J : Type
  F : J → C
  B : Limits.Bicone F
  t : B.IsBilimit
  A : Cone (Discrete.functor F)
  j : J
abbrev JFNewCat3202QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3202QData C
open Classical in
noncomputable abbrev JFNewCat3202QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3202QInputOf C) : S.A.pt ⟶ S.F S.j := letI := S.h; let b := LimitBicone.mk S.B (Limits.Bicone.IsBilimit.mk (B := S.B) S.t.isLimit S.t.isColimit); b.isBilimit.isLimit.lift S.A ≫ b.bicone.π S.j
open Classical in
noncomputable abbrev JFNewCat3202QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3202QInputOf C) : S.A.pt ⟶ S.F S.j := S.A.π.app ⟨S.j⟩
end BilimitSummandComparison
section BinaryBilimitProjection
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3203QData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : HasZeroMorphisms C]
  X : C
  Y : C
  B : BinaryBicone X Y
  t : B.IsBilimit
  A : BinaryFan X Y
abbrev JFNewCat3203QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3203QData C
open Classical in
noncomputable abbrev JFNewCat3203QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3203QInputOf C) : S.A.pt ⟶ S.X := letI := S.h; let b := BinaryBiproductData.mk S.B (BinaryBicone.IsBilimit.mk (b := S.B) S.t.isLimit S.t.isColimit); b.isBilimit.isLimit.lift S.A ≫ b.bicone.fst
open Classical in
noncomputable abbrev JFNewCat3203QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3203QInputOf C) : S.A.pt ⟶ S.X := S.A.fst
end BinaryBilimitProjection
section ImageEmbeddingComparison
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3204QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  A : MonoFactorisation f
  t : IsImage A
  B : MonoFactorisation f
abbrev JFNewCat3204QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3204QData C
open Classical in
noncomputable abbrev JFNewCat3204QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3204QInputOf C) : S.A.I ⟶ S.Y := let i := ImageFactorisation.mk S.A (IsImage.mk (F := S.A) S.t.lift S.t.lift_fac); i.isImage.lift S.B ≫ S.B.m
open Classical in
noncomputable abbrev JFNewCat3204QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3204QInputOf C) : S.A.I ⟶ S.Y := S.A.m
end ImageEmbeddingComparison
section RegularEpiParallelPair
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3205QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  t : RegularEpi f
abbrev JFNewCat3205QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3205QData C
open Classical in
noncomputable abbrev JFNewCat3205QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3205QInputOf C) : S.t.W ⟶ S.Y := (RegularEpi.mk (f := S.f) S.t.W S.t.left S.t.right S.t.w S.t.isColimit).left ≫ S.f
open Classical in
noncomputable abbrev JFNewCat3205QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3205QInputOf C) : S.t.W ⟶ S.Y := S.t.right ≫ S.f
end RegularEpiParallelPair
section RegularMonoParallelPair
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3206QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  t : RegularMono f
abbrev JFNewCat3206QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3206QData C
open Classical in
noncomputable abbrev JFNewCat3206QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3206QInputOf C) : S.X ⟶ S.t.Z := S.f ≫ (RegularMono.mk (f := S.f) S.t.Z S.t.left S.t.right S.t.w S.t.isLimit).left
open Classical in
noncomputable abbrev JFNewCat3206QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3206QInputOf C) : S.X ⟶ S.t.Z := S.f ≫ S.t.right
end RegularMonoParallelPair
section EffectiveEpiDescent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3207QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  t : EffectiveEpiStruct f
  e : X ⟶ Z
  h : ∀ {W : C} (a b : W ⟶ X), a ≫ f = b ≫ f → a ≫ e = b ≫ e
abbrev JFNewCat3207QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3207QData C
open Classical in
noncomputable abbrev JFNewCat3207QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3207QInputOf C) : S.X ⟶ S.Z := S.f ≫ (EffectiveEpiStruct.mk (f := S.f) S.t.desc S.t.fac S.t.uniq).desc S.e S.h
open Classical in
noncomputable abbrev JFNewCat3207QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3207QInputOf C) : S.X ⟶ S.Z := S.e
end EffectiveEpiDescent
section LeftFractionCommonDenominator
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3208QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  W : MorphismProperty C
  f : X ⟶ Z
  g : X ⟶ Z
  u : Y ⟶ Z
  h : W u
abbrev JFNewCat3208QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3208QData C
open Classical in
noncomputable abbrev JFNewCat3208QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3208QInputOf C) : S.Y ⟶ S.Z := (MorphismProperty.LeftFraction₂.mk (W := S.W) S.f S.g S.u S.h).s
open Classical in
noncomputable abbrev JFNewCat3208QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3208QInputOf C) : S.Y ⟶ S.Z := (MorphismProperty.LeftFraction.mk (W := S.W) S.f S.u S.h).s
end LeftFractionCommonDenominator
section RightFractionCommonDenominator
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3209QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  W : MorphismProperty C
  f : Z ⟶ Y
  g : Z ⟶ Y
  u : Z ⟶ X
  h : W u
abbrev JFNewCat3209QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3209QData C
open Classical in
noncomputable abbrev JFNewCat3209QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3209QInputOf C) : S.Z ⟶ S.X := (MorphismProperty.RightFraction₂.mk (W := S.W) S.u S.h S.f S.g).s
open Classical in
noncomputable abbrev JFNewCat3209QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3209QInputOf C) : S.Z ⟶ S.X := (MorphismProperty.RightFraction.mk (W := S.W) S.u S.h S.f).s
end RightFractionCommonDenominator
section SplitEqualizerRetraction
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3210QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : X ⟶ Y
  i : Z ⟶ X
  t : IsSplitEqualizer f g i
abbrev JFNewCat3210QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3210QData C
open Classical in
noncomputable abbrev JFNewCat3210QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3210QInputOf C) : S.Z ⟶ S.Z := S.i ≫ (IsSplitEqualizer.mk (f := S.f) (g := S.g) (ι := S.i) S.t.leftRetraction S.t.rightRetraction S.t.condition S.t.ι_leftRetraction S.t.bottom_rightRetraction S.t.top_rightRetraction).leftRetraction
open Classical in
noncomputable abbrev JFNewCat3210QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3210QInputOf C) : S.Z ⟶ S.Z := 𝟙 _
end SplitEqualizerRetraction
section SplitCoequalizerSection
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3211QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : X ⟶ Y
  p : Y ⟶ Z
  t : IsSplitCoequalizer f g p
abbrev JFNewCat3211QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3211QData C
open Classical in
noncomputable abbrev JFNewCat3211QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3211QInputOf C) : S.Z ⟶ S.Z := (IsSplitCoequalizer.mk (f := S.f) (g := S.g) (π := S.p) S.t.rightSection S.t.leftSection S.t.condition S.t.rightSection_π S.t.leftSection_bottom S.t.leftSection_top).rightSection ≫ S.p
open Classical in
noncomputable abbrev JFNewCat3211QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3211QInputOf C) : S.Z ⟶ S.Z := 𝟙 _
end SplitCoequalizerSection
section FullyFaithfulPreimage
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3212QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  t : F.FullyFaithful
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFNewCat3212QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3212QData C
open Classical in
noncomputable abbrev JFNewCat3212QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3212QInputOf C) : S.X ⟶ S.Y := letI := S.d; (Functor.FullyFaithful.mk (F := S.F) S.t.preimage S.t.map_preimage S.t.preimage_map).preimage (S.F.map S.f)
open Classical in
noncomputable abbrev JFNewCat3212QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3212QInputOf C) : S.X ⟶ S.Y := S.f
end FullyFaithfulPreimage
section RepresentationInverseImage
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3213QData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Cᵒᵖ ⥤ Type
  X : C
  Y : C
  t : F.RepresentableBy Y
  f : X ⟶ Y
abbrev JFNewCat3213QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3213QData C
open Classical in
noncomputable abbrev JFNewCat3213QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3213QInputOf C) : S.X ⟶ S.Y := let a := Functor.RepresentableBy.mk (F := S.F) (Y := S.Y) S.t.homEquiv S.t.homEquiv_comp; a.homEquiv.symm (a.homEquiv S.f)
open Classical in
noncomputable abbrev JFNewCat3213QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3213QInputOf C) : S.X ⟶ S.Y := S.f
end RepresentationInverseImage
section CorepresentationInverseImage
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3214QData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  X : C
  Y : C
  t : F.CorepresentableBy X
  f : X ⟶ Y
abbrev JFNewCat3214QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3214QData C
open Classical in
noncomputable abbrev JFNewCat3214QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3214QInputOf C) : S.X ⟶ S.Y := let a := Functor.CorepresentableBy.mk (F := S.F) (X := S.X) S.t.homEquiv S.t.homEquiv_comp; a.homEquiv.symm (a.homEquiv S.f)
open Classical in
noncomputable abbrev JFNewCat3214QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3214QInputOf C) : S.X ⟶ S.Y := S.f
end CorepresentationInverseImage
section MonadUnitMap
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3215QData (C : Type) [Leanify.Types.SmallCategory C] where
  M : CategoryTheory.Monad C
  N : CategoryTheory.Monad C
  t : MonadHom M N
  X : C
abbrev JFNewCat3215QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3215QData C
open Classical in
noncomputable abbrev JFNewCat3215QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3215QInputOf C) : S.X ⟶ S.N.obj S.X := let m := CategoryTheory.Monad.mk S.M.toFunctor S.M.η S.M.μ S.M.assoc S.M.left_unit S.M.right_unit; m.η.app S.X ≫ (MonadHom.mk (T₁ := m) (T₂ := S.N) S.t.toNatTrans S.t.app_η S.t.app_μ).app S.X
open Classical in
noncomputable abbrev JFNewCat3215QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3215QInputOf C) : S.X ⟶ S.N.obj S.X := S.N.η.app S.X
end MonadUnitMap
section ComonadCounitMap
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3216QData (C : Type) [Leanify.Types.SmallCategory C] where
  M : Comonad C
  N : Comonad C
  t : ComonadHom M N
  X : C
abbrev JFNewCat3216QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3216QData C
open Classical in
noncomputable abbrev JFNewCat3216QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3216QInputOf C) : S.M.obj S.X ⟶ S.X := let m := Comonad.mk S.M.toFunctor S.M.ε S.M.δ S.M.coassoc S.M.left_counit S.M.right_counit; (ComonadHom.mk (M := m) (N := S.N) S.t.toNatTrans S.t.app_ε S.t.app_δ).app S.X ≫ S.N.ε.app S.X
open Classical in
noncomputable abbrev JFNewCat3216QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3216QInputOf C) : S.M.obj S.X ⟶ S.X := S.M.ε.app S.X
end ComonadCounitMap
section DifferentialMorphismSquare
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3217QData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : HasZeroMorphisms C]
  [s : HasShift C ℤ]
  A : DifferentialObject ℤ C
  B : DifferentialObject ℤ C
  t : A.Hom B
abbrev JFNewCat3217QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3217QData C
open Classical in
noncomputable abbrev JFNewCat3217QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3217QInputOf C) : (letI := S.h; letI := S.s; S.A.obj ⟶ (shiftFunctor C (1 : ℤ)).obj S.B.obj) := letI := S.h; letI := S.s; let a := DifferentialObject.mk (S := ℤ) S.A.obj S.A.d S.A.d_squared; (DifferentialObject.Hom.mk (X := a) (Y := S.B) S.t.f S.t.comm).f ≫ S.B.d
open Classical in
noncomputable abbrev JFNewCat3217QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3217QInputOf C) : (letI := S.h; letI := S.s; S.A.obj ⟶ (shiftFunctor C (1 : ℤ)).obj S.B.obj) := letI := S.h; letI := S.s; S.A.d ≫ (shiftFunctor C (1 : ℤ)).map S.t.f
end DifferentialMorphismSquare
section LeftHomotopyEndpoint
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3218QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  P : HomotopicalAlgebra.Precylinder X
  f : X ⟶ Y
  g : X ⟶ Y
  t : P.LeftHomotopy f g
abbrev JFNewCat3218QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3218QData C
open Classical in
noncomputable abbrev JFNewCat3218QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3218QInputOf C) : S.X ⟶ S.Y := let p := HomotopicalAlgebra.Precylinder.mk (A := S.X) S.P.I S.P.i₀ S.P.i₁ S.P.π S.P.i₀_π S.P.i₁_π; let t := HomotopicalAlgebra.Precylinder.LeftHomotopy.mk (P := p) (f := S.f) (g := S.g) S.t.h S.t.h₀ S.t.h₁; p.i₀ ≫ t.h
open Classical in
noncomputable abbrev JFNewCat3218QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3218QInputOf C) : S.X ⟶ S.Y := S.f
end LeftHomotopyEndpoint
section RightHomotopyEndpoint
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3219QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  P : HomotopicalAlgebra.PrepathObject Y
  f : X ⟶ Y
  g : X ⟶ Y
  t : P.RightHomotopy f g
abbrev JFNewCat3219QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3219QData C
open Classical in
noncomputable abbrev JFNewCat3219QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3219QInputOf C) : S.X ⟶ S.Y := let p := HomotopicalAlgebra.PrepathObject.mk (A := S.Y) S.P.P S.P.p₀ S.P.p₁ S.P.ι S.P.ι_p₀ S.P.ι_p₁; let t := HomotopicalAlgebra.PrepathObject.RightHomotopy.mk (P := p) (f := S.f) (g := S.g) S.t.h S.t.h₀ S.t.h₁; t.h ≫ p.p₀
open Classical in
noncomputable abbrev JFNewCat3219QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3219QInputOf C) : S.X ⟶ S.Y := S.f
end RightHomotopyEndpoint
section CylinderEndpointProjection
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3220QData (C : Type) [Leanify.Types.SmallCategory C] where
  [w : HomotopicalAlgebra.CategoryWithWeakEquivalences C]
  X : C
  P : HomotopicalAlgebra.Precylinder X
  h : HomotopicalAlgebra.WeakEquivalence P.π
abbrev JFNewCat3220QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3220QData C
open Classical in
noncomputable abbrev JFNewCat3220QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3220QInputOf C) : S.X ⟶ S.X := letI := S.w; let t := HomotopicalAlgebra.Cylinder.mk S.P S.h; t.i₁ ≫ t.π
open Classical in
noncomputable abbrev JFNewCat3220QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3220QInputOf C) : S.X ⟶ S.X := 𝟙 _
end CylinderEndpointProjection
section ConstantPathEndpoint
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3221QData (C : Type) [Leanify.Types.SmallCategory C] where
  [w : HomotopicalAlgebra.CategoryWithWeakEquivalences C]
  X : C
  P : HomotopicalAlgebra.PrepathObject X
  h : HomotopicalAlgebra.WeakEquivalence P.ι
abbrev JFNewCat3221QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3221QData C
open Classical in
noncomputable abbrev JFNewCat3221QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3221QInputOf C) : S.X ⟶ S.X := letI := S.w; let t := HomotopicalAlgebra.PathObject.mk S.P S.h; t.ι ≫ t.p₁
open Classical in
noncomputable abbrev JFNewCat3221QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3221QInputOf C) : S.X ⟶ S.X := 𝟙 _
end ConstantPathEndpoint
section CofibrantBrownSplitting
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3222QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : HomotopicalAlgebra.ModelCategory C]
  X : C
  Y : C
  f : X ⟶ Y
  t : HomotopicalAlgebra.CofibrantBrownFactorization f
abbrev JFNewCat3222QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3222QData C
open Classical in
noncomputable abbrev JFNewCat3222QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3222QInputOf C) : S.Y ⟶ S.Y := letI := S.m; let t := HomotopicalAlgebra.CofibrantBrownFactorization.mk (f := S.f) S.t.toMapFactorizationData S.t.s S.t.s_p S.t.cofibration_s; t.s ≫ t.p
open Classical in
noncomputable abbrev JFNewCat3222QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3222QInputOf C) : S.Y ⟶ S.Y := 𝟙 _
end CofibrantBrownSplitting
section FibrantBrownSplitting
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3223QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : HomotopicalAlgebra.ModelCategory C]
  X : C
  Y : C
  f : X ⟶ Y
  t : HomotopicalAlgebra.FibrantBrownFactorization f
abbrev JFNewCat3223QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3223QData C
open Classical in
noncomputable abbrev JFNewCat3223QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3223QInputOf C) : S.X ⟶ S.X := letI := S.m; let t := HomotopicalAlgebra.FibrantBrownFactorization.mk (f := S.f) S.t.toMapFactorizationData S.t.r S.t.i_r S.t.fibration_r; t.i ≫ t.r
open Classical in
noncomputable abbrev JFNewCat3223QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3223QInputOf C) : S.X ⟶ S.X := 𝟙 _
end FibrantBrownSplitting
section SplitSimplicialNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3224QData (C : Type) [Leanify.Types.SmallCategory C] where
  A : SimplicialObject.Split C
  B : SimplicialObject.Split C
  t : A.Hom B
  n : ℕ
abbrev JFNewCat3224QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3224QData C
open Classical in
noncomputable abbrev JFNewCat3224QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3224QInputOf C) : S.A.s.N S.n ⟶ S.B.X.obj (op ⟨S.n⟩) := let a := SimplicialObject.Split.mk S.A.X (SimplicialObject.Splitting.mk (X := S.A.X) S.A.s.N S.A.s.ι S.A.s.isColimit'); let f := SimplicialObject.Split.Hom.mk (S₁ := a) (S₂ := S.B) S.t.F S.t.f S.t.comm; a.s.ι S.n ≫ f.F.app (op ⟨S.n⟩)
open Classical in
noncomputable abbrev JFNewCat3224QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3224QInputOf C) : S.A.s.N S.n ⟶ S.B.X.obj (op ⟨S.n⟩) := S.t.f S.n ≫ S.B.s.ι S.n
end SplitSimplicialNaturality
section SimplicialSingletonFaces
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3225QData (C : Type) where
  F : Set (Finset C)
  h : IsRelLowerSet F Finset.Nonempty
  k : ∀ v : C, {v} ∈ F
abbrev JFNewCat3225QInputOf (C : Type) := JFNewCat3225QData C
open Classical in
noncomputable abbrev JFNewCat3225QLawOf {C : Type} (S : JFNewCat3225QInputOf C) : Prop := let t := AbstractSimplicialComplex.mk (PreAbstractSimplicialComplex.mk S.F S.h) S.k; ∀ v : C, {v} ∈ t.faces
end SimplicialSingletonFaces
section RelativeSimplicialEndpoint
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3226QData (C : Type) where
  X : SSet.{0}
  Y : SSet.{0}
  A : X.Subcomplex
  B : Y.Subcomplex
  r : A.toSSet ⟶ B.toSSet
  f : SSet.RelativeMorphism A B r
  g : SSet.RelativeMorphism A B r
  t : C → SSet.RelativeMorphism.Homotopy f g
abbrev JFNewCat3226QInputOf (C : Type) := JFNewCat3226QData C
open Classical in
noncomputable abbrev JFNewCat3226QLawOf {C : Type} (S : JFNewCat3226QInputOf C) : Prop := let f := SSet.RelativeMorphism.mk (A := S.A) (B := S.B) (φ := S.r) S.f.map S.f.comm; ∀ i : C, SSet.ι₀ ≫ (SSet.RelativeMorphism.Homotopy.mk (f := f) (g := S.g) (S.t i).h (S.t i).h₀ (S.t i).h₁ (S.t i).rel).h = f.map
end RelativeSimplicialEndpoint
section ProjectiveLiftComposite
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3227QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  P : C
  [p : Projective P]
  f : P ⟶ X
  [e : Epi f]
  g : Y ⟶ X
  [q : Epi g]
abbrev JFNewCat3227QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3227QData C
open Classical in
noncomputable abbrev JFNewCat3227QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3227QInputOf C) : S.P ⟶ S.X := letI := S.p; letI := S.e; letI := S.q; let a := ProjectivePresentation.mk S.P S.f; Projective.factorThru a.f S.g ≫ S.g
open Classical in
noncomputable abbrev JFNewCat3227QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3227QInputOf C) : S.P ⟶ S.X := S.f
end ProjectiveLiftComposite
section InjectivePresentationExtension
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3228QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  J : C
  [j : Injective J]
  f : X ⟶ J
  m : Mono f
  g : X ⟶ Y
  [q : Mono g]
abbrev JFNewCat3228QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3228QData C
open Classical in
noncomputable abbrev JFNewCat3228QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3228QInputOf C) : S.X ⟶ S.J := letI := S.j; letI := S.q; let a := InjectivePresentation.mk S.J S.j S.f S.m; S.g ≫ Injective.factorThru a.f S.g
open Classical in
noncomputable abbrev JFNewCat3228QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3228QInputOf C) : S.X ⟶ S.J := S.f
end InjectivePresentationExtension
section MapFactorizationComposite
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3229QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  W : MorphismProperty C
  V : MorphismProperty C
  f : X ⟶ Y
  i : X ⟶ Z
  p : Z ⟶ Y
  h : i ≫ p = f
  a : W i
  b : V p
abbrev JFNewCat3229QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3229QData C
open Classical in
noncomputable abbrev JFNewCat3229QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3229QInputOf C) : S.X ⟶ S.Y := let t := MorphismProperty.MapFactorizationData.mk (f := S.f) (W₁ := S.W) (W₂ := S.V) S.Z S.i S.p S.h S.a S.b; t.i ≫ t.p
open Classical in
noncomputable abbrev JFNewCat3229QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3229QInputOf C) : S.X ⟶ S.Y := S.f
end MapFactorizationComposite
section SquareMorphismBoundary
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3230QData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Square C
  B : Square C
  t : A.Hom B
abbrev JFNewCat3230QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3230QData C
open Classical in
noncomputable abbrev JFNewCat3230QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3230QInputOf C) : S.A.X₁ ⟶ S.B.X₂ := let τ := Square.Hom.mk (sq₁ := S.A) (sq₂ := S.B) S.t.τ₁ S.t.τ₂ S.t.τ₃ S.t.τ₄ S.t.comm₁₂ S.t.comm₁₃ S.t.comm₂₄ S.t.comm₃₄; S.A.f₁₂ ≫ τ.τ₂
open Classical in
noncomputable abbrev JFNewCat3230QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3230QInputOf C) : S.A.X₁ ⟶ S.B.X₂ := S.t.τ₁ ≫ S.B.f₁₂
end SquareMorphismBoundary
section AdjunctionMateFormula
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3231QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D ⥤ C
  X : C
  Y : D
  f : F.obj X ⟶ Y
  t : Adjunction.CoreHomEquivUnitCounit F G
abbrev JFNewCat3231QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3231QData C
open Classical in
noncomputable abbrev JFNewCat3231QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3231QInputOf C) : (letI := S.d; S.X ⟶ S.G.obj S.Y) := letI := S.d; let a := Adjunction.CoreHomEquivUnitCounit.mk (F := S.F) (G := S.G) S.t.homEquiv S.t.unit S.t.counit S.t.homEquiv_unit S.t.homEquiv_counit; a.homEquiv S.X S.Y S.f
open Classical in
noncomputable abbrev JFNewCat3231QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3231QInputOf C) : (letI := S.d; S.X ⟶ S.G.obj S.Y) := letI := S.d; S.t.unit.app S.X ≫ S.G.map S.f
end AdjunctionMateFormula
section AdjunctionTransposeNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3232QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D ⥤ C
  X : C
  Y : D
  f : F.obj X ⟶ Y
  Z : D
  g : Y ⟶ Z
  t : Adjunction.CoreHomEquiv F G
abbrev JFNewCat3232QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3232QData C
open Classical in
noncomputable abbrev JFNewCat3232QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3232QInputOf C) : (letI := S.d; S.X ⟶ S.G.obj S.Z) := letI := S.d; let a := Adjunction.CoreHomEquiv.mk (F := S.F) (G := S.G) S.t.homEquiv S.t.homEquiv_naturality_left_symm S.t.homEquiv_naturality_right; a.homEquiv S.X S.Z (S.f ≫ S.g)
open Classical in
noncomputable abbrev JFNewCat3232QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3232QInputOf C) : (letI := S.d; S.X ⟶ S.G.obj S.Z) := letI := S.d; S.t.homEquiv S.X S.Y S.f ≫ S.G.map S.g
end AdjunctionTransposeNaturality
section AdjunctionTriangleComponent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3233QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D ⥤ C
  Y : D
  t : Adjunction.CoreUnitCounit F G
abbrev JFNewCat3233QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3233QData C
open Classical in
noncomputable abbrev JFNewCat3233QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3233QInputOf C) : (letI := S.d; S.G.obj S.Y ⟶ S.G.obj S.Y) := letI := S.d; let a := Adjunction.CoreUnitCounit.mk (F := S.F) (G := S.G) S.t.unit S.t.counit S.t.left_triangle S.t.right_triangle; a.unit.app (S.G.obj S.Y) ≫ S.G.map (a.counit.app S.Y)
open Classical in
noncomputable abbrev JFNewCat3233QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3233QInputOf C) : (letI := S.d; S.G.obj S.Y ⟶ S.G.obj S.Y) := letI := S.d; 𝟙 _
end AdjunctionTriangleComponent
section CoveringSievePullback
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3234QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  J : GrothendieckTopology C
  R : Sieve X
  h : R ∈ J X
  f : Y ⟶ X
abbrev JFNewCat3234QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3234QData C
open Classical in
noncomputable abbrev JFNewCat3234QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3234QInputOf C) : Prop := let j := GrothendieckTopology.mk S.J.sieves S.J.top_mem' S.J.pullback_stable' S.J.transitive'; let r := Sieve.mk S.R.arrows S.R.downward_closed; r.pullback S.f ∈ j S.Y
end CoveringSievePullback
section SubfunctorImageMembership
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3235QData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  A : Subfunctor F
  X : C
  Y : C
  f : X ⟶ Y
  x : F.obj X
  h : x ∈ A.obj X
abbrev JFNewCat3235QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3235QData C
open Classical in
noncomputable abbrev JFNewCat3235QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3235QInputOf C) : Prop := let a := Subfunctor.mk (F := S.F) S.A.obj S.A.map; S.F.map S.f S.x ∈ a.obj S.Y
end SubfunctorImageMembership
section ChosenPullbackLiftProjection
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3236QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  T : C
  f : X ⟶ Z
  g : Y ⟶ Z
  P : ChosenPullback f g
  a : T ⟶ X
  b : T ⟶ Y
  c : T ⟶ Z
  t : P.LiftStruct a b c
abbrev JFNewCat3236QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3236QData C
open Classical in
noncomputable abbrev JFNewCat3236QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3236QInputOf C) : S.T ⟶ S.X := let p := ChosenPullback.mk (f₁ := S.f) (f₂ := S.g) S.P.pullback S.P.p₁ S.P.p₂ S.P.condition S.P.isLimit S.P.p S.P.hp₁; let t := ChosenPullback.LiftStruct.mk (h := p) (g₁ := S.a) (g₂ := S.b) (b := S.c) S.t.f S.t.f_p₁ S.t.f_p₂ S.t.f_p; t.f ≫ p.p₁
open Classical in
noncomputable abbrev JFNewCat3236QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3236QInputOf C) : S.T ⟶ S.X := S.a
end ChosenPullbackLiftProjection
section ImageMapSquare
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3237QData (C : Type) [Leanify.Types.SmallCategory C] where
  f : Arrow C
  g : Arrow C
  [u : HasImage f.hom]
  [v : HasImage g.hom]
  q : f ⟶ g
  t : ImageMap q
abbrev JFNewCat3237QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3237QData C
open Classical in
noncomputable abbrev JFNewCat3237QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3237QInputOf C) : (letI := S.u; image S.f.hom ⟶ S.g.right) := letI := S.u; letI := S.v; (ImageMap.mk (sq := S.q) S.t.map S.t.map_ι).map ≫ image.ι S.g.hom
open Classical in
noncomputable abbrev JFNewCat3237QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3237QInputOf C) : (letI := S.u; image S.f.hom ⟶ S.g.right) := letI := S.u; image.ι S.f.hom ≫ S.q.right
end ImageMapSquare
section RestrictedCommaSquare
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3238QData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Leanify.Types.SmallCategory A]
  B : Type
  [b : Leanify.Types.SmallCategory B]
  L : A ⥤ C
  R : B ⥤ C
  P : MorphismProperty C
  Q : MorphismProperty A
  W : MorphismProperty B
  X : MorphismProperty.Comma L R P Q W
  Y : MorphismProperty.Comma L R P Q W
  t : X.Hom Y
abbrev JFNewCat3238QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3238QData C
open Classical in
noncomputable abbrev JFNewCat3238QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3238QInputOf C) : (letI := S.a; letI := S.b; S.L.obj S.X.left ⟶ S.R.obj S.Y.right) := letI := S.a; letI := S.b; let x := MorphismProperty.Comma.mk (P := S.P) (Q := S.Q) (W := S.W) S.X.toComma S.X.prop; let t := MorphismProperty.Comma.Hom.mk (X := x) (Y := S.Y) S.t.toCommaMorphism S.t.prop_hom_left S.t.prop_hom_right; S.L.map t.left ≫ S.Y.hom
open Classical in
noncomputable abbrev JFNewCat3238QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3238QInputOf C) : (letI := S.a; letI := S.b; S.L.obj S.X.left ⟶ S.R.obj S.Y.right) := letI := S.a; letI := S.b; S.X.hom ≫ S.R.map S.t.right
end RestrictedCommaSquare
section MultiforkLegCondition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3239QData (C : Type) [Leanify.Types.SmallCategory C] where
  J : MulticospanShape.{0,0}
  I : MulticospanIndex J C
  K : Multifork I
  b : J.R
abbrev JFNewCat3239QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3239QData C
open Classical in
noncomputable abbrev JFNewCat3239QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3239QInputOf C) : S.K.pt ⟶ S.I.right S.b := let i := MulticospanIndex.mk (J := S.J) S.I.left S.I.right S.I.fst S.I.snd; S.K.ι (S.J.fst S.b) ≫ i.fst S.b
open Classical in
noncomputable abbrev JFNewCat3239QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3239QInputOf C) : S.K.pt ⟶ S.I.right S.b := S.K.ι (S.J.snd S.b) ≫ S.I.snd S.b
end MultiforkLegCondition
section MulticoforkLegCondition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3240QData (C : Type) [Leanify.Types.SmallCategory C] where
  J : MultispanShape.{0,0}
  I : MultispanIndex J C
  K : Multicofork I
  a : J.L
abbrev JFNewCat3240QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3240QData C
open Classical in
noncomputable abbrev JFNewCat3240QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3240QInputOf C) : S.I.left S.a ⟶ S.K.pt := let j := MultispanShape.mk S.J.L S.J.R S.J.fst S.J.snd; let i := MultispanIndex.mk (J := j) S.I.left S.I.right S.I.fst S.I.snd; i.fst S.a ≫ S.K.π (j.fst S.a)
open Classical in
noncomputable abbrev JFNewCat3240QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3240QInputOf C) : S.I.left S.a ⟶ S.K.pt := S.I.snd S.a ≫ S.K.π (S.J.snd S.a)
end MulticoforkLegCondition

section
structure JBRestrictedComplexOperatorOf (E : Type) [TopologicalSpace E] where
  f : ℂ →L[ℂ] ℂ
  x : ℂ
  g : ContinuousMap ℂ E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBRestrictedComplexOperatorFirstOf (z : JBRestrictedComplexOperatorOf E) : E :=
  z.g (ContinuousLinearMap.restrictScalars ℝ z.f z.x)
noncomputable abbrev JBRestrictedComplexOperatorSecondOf (z : JBRestrictedComplexOperatorOf E) : E :=
  z.g (z.f z.x)
noncomputable abbrev JBRestrictedComplexOperatorTest0Of (z : JBRestrictedComplexOperatorOf E) : Prop :=
  ‖ContinuousLinearMap.restrictScalarsIsometry ℂ ℂ ℂ ℝ ℝ z.f‖ = ‖z.f‖
end
section
structure JBRealDeterminantOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  a : ℝ
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBRealDeterminantFirstOf (z : JBRealDeterminantOf E) : E :=
  ContinuousLinearMap.det (ContinuousLinearMap.toSpanSingleton ℝ z.a) • z.x
noncomputable abbrev JBRealDeterminantSecondOf (z : JBRealDeterminantOf E) : E :=
  z.a • z.x
noncomputable abbrev JBRealDeterminantTest0Of (z : JBRealDeterminantOf E) : Prop :=
  ContinuousLinearMap.det (ContinuousLinearMap.toSpanSingleton ℝ z.a) = z.a
noncomputable abbrev JBRealDeterminantTest1Of (z : JBRealDeterminantOf E) : Prop :=
  ContinuousLinearMap.mulLeftRight ℝ ℝ z.a z.a 1 = z.a * z.a
end
section
structure JBZeroPreservingCompositeOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : ContinuousMapZero E E
  g : ContinuousMapZero E E
  h : ContinuousMapZero E ℝ
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBZeroPreservingCompositeFirstOf (z : JBZeroPreservingCompositeOf E) : E :=
  ContinuousMapZero.comp z.f z.g z.x
noncomputable abbrev JBZeroPreservingCompositeSecondOf (z : JBZeroPreservingCompositeOf E) : E :=
  z.f (z.g z.x)
noncomputable abbrev JBZeroPreservingCompositeTest0Of (z : JBZeroPreservingCompositeOf E) : Prop :=
  ContinuousMapZero.mkD z.f z.g = z.f
noncomputable abbrev JBZeroPreservingCompositeTest1Of (z : JBZeroPreservingCompositeOf E) : Prop :=
  ContinuousMapZero.toContinuousMapCLM ℝ z.h = ContinuousMapZero.toContinuousMapHom z.h
end
section
structure JBOperatorSubstitutionOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  b : E →L[ℝ] E →L[ℝ] E
  f : E →L[ℝ] E
  g : E →L[ℝ] E
  x : E
  y : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBOperatorSubstitutionFirstOf (z : JBOperatorSubstitutionOf E) : E :=
  ContinuousLinearMap.precompR E z.b z.x z.f z.y
noncomputable abbrev JBOperatorSubstitutionSecondOf (z : JBOperatorSubstitutionOf E) : E :=
  z.b z.x (z.f z.y)
noncomputable abbrev JBOperatorSubstitutionTest0Of (z : JBOperatorSubstitutionOf E) : Prop :=
  ContinuousLinearMap.postcomp E z.g z.f z.x = z.g (z.f z.x)
end
section
structure JBComplexObservedRealOf (E : Type) [TopologicalSpace E] where
  f : ContinuousMap E ℝ
  g : ContinuousMap ℝ E
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBComplexObservedRealFirstOf (z : JBComplexObservedRealOf E) : E :=
  z.g (Complex.reCLM (ContinuousMap.realToRCLike ℂ z.f z.x))
noncomputable abbrev JBComplexObservedRealSecondOf (z : JBComplexObservedRealOf E) : E :=
  z.g (z.f z.x)
noncomputable abbrev JBComplexObservedRealTest0Of (z : JBComplexObservedRealOf E) : Prop :=
  Complex.imCLM (ContinuousMap.realToRCLike ℂ z.f z.x) = 0
end
section
structure JBLocalRealAlgebraOf (E : Type) [TopologicalSpace E] where
  x : E
  f : LocallyConstant E ℝ
  g : ContinuousMap ℝ E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBLocalRealAlgebraFirstOf (z : JBLocalRealAlgebraOf E) : E :=
  z.g (LocallyConstant.toContinuousMapAlgHom ℝ z.f z.x)
noncomputable abbrev JBLocalRealAlgebraSecondOf (z : JBLocalRealAlgebraOf E) : E :=
  z.g (LocallyConstant.toContinuousMapLinearMap ℝ z.f z.x)
noncomputable abbrev JBLocalRealAlgebraTest0Of (z : JBLocalRealAlgebraOf E) : Prop :=
  LocallyConstant.toContinuousMapAddMonoidHom z.f = LocallyConstant.toContinuousMapMonoidHom z.f
end
section
structure JBLocalCoordinateOf (E : Type) [TopologicalSpace E] where
  d : DiscreteTopology E
  x : E
  f : LocallyConstant E (ℕ → E)
  a : ℕ → E
  i : ℕ
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBLocalCoordinateFirstOf (z : JBLocalCoordinateOf E) : E :=
  LocallyConstant.flip z.f z.i z.x
noncomputable abbrev JBLocalCoordinateSecondOf (z : JBLocalCoordinateOf E) : E :=
  z.f z.x z.i
noncomputable abbrev JBLocalCoordinateTest0Of (z : JBLocalCoordinateOf E) : Prop :=
  letI := z.d; LocallyConstant.eval (X := fun _ : ℕ => E) z.i z.a = z.a z.i
end
section
structure JBMeasurablePartitionLawOf (E : Type) [MeasurableSpace E] where
  s : Set E
  h : MeasurableSet s
  x : E
variable {E : Type} [MeasurableSpace E]
noncomputable abbrev JBMeasurablePartitionLawFirstOf (z : JBMeasurablePartitionLawOf E) : E :=
  (MeasurableEquiv.Set.rangeInl (α := E) (β := E)) ⟨Sum.inl z.x,⟨z.x,rfl⟩⟩
noncomputable abbrev JBMeasurablePartitionLawSecondOf (z : JBMeasurablePartitionLawOf E) : E :=
  (MeasurableEquiv.Set.rangeInr (α := E) (β := E)) ⟨Sum.inr z.x,⟨z.x,rfl⟩⟩
noncomputable abbrev JBMeasurablePartitionLawTest0Of (z : JBMeasurablePartitionLawOf E) : Prop :=
  open Classical in let e := MeasurableEquiv.sumCompl z.h; e (e.symm z.x) = z.x
end
section
structure JBTopDistributionLawOf (E : Type) [TopologicalSpace E] where
  x : E
  y : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBTopDistributionLawFirstOf (z : JBTopDistributionLawOf E) : E :=
  ((Homeomorph.sumProdDistrib (X := E) (Y := E) (Z := E)).symm (Sum.inl (z.x,z.y))).2
noncomputable abbrev JBTopDistributionLawSecondOf (z : JBTopDistributionLawOf E) : E :=
  z.y
noncomputable abbrev JBTopDistributionLawTest0Of (z : JBTopDistributionLawOf E) : Prop :=
  let f := Homeomorph.prodSumDistrib (X := E) (Y := E) (Z := E); f.symm (f (z.x, Sum.inr z.y)) = (z.x, Sum.inr z.y)
end
section
structure JBRealEndpointLawOf (E : Type) [TopologicalSpace E] where
  r : ℝ
  f : ContinuousMap ℝ E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBRealEndpointLawFirstOf (z : JBRealEndpointLawOf E) : E :=
  z.f (WithTop.neTopHomeomorph ℝ ⟨↑z.r,WithTop.coe_ne_top⟩)
noncomputable abbrev JBRealEndpointLawSecondOf (z : JBRealEndpointLawOf E) : E :=
  z.f (WithBot.neBotHomeomorph ℝ ⟨↑z.r,WithBot.coe_ne_bot⟩)
noncomputable abbrev JBRealEndpointLawTest0Of (z : JBRealEndpointLawOf E) : Prop :=
  let f := WithTop.MeasurableEquiv.neTopEquiv (ι := ℝ); f (f.symm z.r) = z.r
end
section
structure JBCompactSupportAtPointOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : CompactlySupportedContinuousMap E E
  g : ContinuousMap E E
  h : g 0 = 0
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBCompactSupportAtPointFirstOf (z : JBCompactSupportAtPointOf E) : E :=
  CompactlySupportedContinuousMap.mk z.f.toContinuousMap z.f.hasCompactSupport' z.x
noncomputable abbrev JBCompactSupportAtPointSecondOf (z : JBCompactSupportAtPointOf E) : E :=
  z.f z.x
noncomputable abbrev JBCompactSupportAtPointTest0Of (z : JBCompactSupportAtPointOf E) : Prop :=
  CompactlySupportedContinuousMap.copy z.f (fun x => z.f x) rfl z.x = z.f z.x
noncomputable abbrev JBCompactSupportAtPointTest1Of (z : JBCompactSupportAtPointOf E) : Prop :=
  CompactlySupportedContinuousMap.compLeft z.g z.f z.x = z.g (z.f z.x)
end
section
structure JBVanishingPointOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : ZeroAtInftyContinuousMap E E
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBVanishingPointFirstOf (z : JBVanishingPointOf E) : E :=
  ZeroAtInftyContinuousMap.mk z.f.toContinuousMap z.f.zero_at_infty' z.x
noncomputable abbrev JBVanishingPointSecondOf (z : JBVanishingPointOf E) : E :=
  z.f z.x
noncomputable abbrev JBVanishingPointTest0Of (z : JBVanishingPointOf E) : Prop :=
  ZeroAtInftyContinuousMap.copy z.f (fun x => z.f x) rfl z.x = z.f z.x
end
section
structure JBSchwartzAffineOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : SchwartzMap E E
  g : ContinuousAffineMap ℝ E E
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBSchwartzAffineFirstOf (z : JBSchwartzAffineOf E) : E :=
  ContinuousAffineMap.toContinuousMap z.g (SchwartzMap.toContinuousMap z.f z.x)
noncomputable abbrev JBSchwartzAffineSecondOf (z : JBSchwartzAffineOf E) : E :=
  z.g (z.f z.x)
noncomputable abbrev JBSchwartzAffineTest0Of (z : JBSchwartzAffineOf E) : Prop :=
  Continuous (fun x => z.g (z.f x))
end
section
structure JBPointInclusionsOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  x : E
  f : NormedAddGroupHom E E
  g : NormedAddGroupHom E E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBPointInclusionsFirstOf (z : JBPointInclusionsOf E) : E :=
  (LinearIsometry.inl ℝ E E z.x).1
noncomputable abbrev JBPointInclusionsSecondOf (z : JBPointInclusionsOf E) : E :=
  (LinearIsometry.inr ℝ E E z.x).2
noncomputable abbrev JBPointInclusionsTest0Of (z : JBPointInclusionsOf E) : Prop :=
  ‖LinearIsometry.single ℝ (fun _ : Fin 2 => E) 0 z.x‖ = ‖z.x‖
noncomputable abbrev JBPointInclusionsTest1Of (z : JBPointInclusionsOf E) : Prop :=
  NormedAddGroupHom.compHom z.g z.f z.x = z.g (z.f z.x)
end
section
structure JBSplitCoordinatesOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : Fin 2 ⊕ Fin 2 → E
  v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)
  i : Fin 2
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBSplitCoordinatesFirstOf (z : JBSplitCoordinatesOf E) : E :=
  (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin 2) (Fin 2) (fun _ => E) z.f).1 z.i
noncomputable abbrev JBSplitCoordinatesSecondOf (z : JBSplitCoordinatesOf E) : E :=
  (IsometryEquiv.sumArrowIsometryEquivProdArrow z.f).1 z.i
noncomputable abbrev JBSplitCoordinatesTest0Of (z : JBSplitCoordinatesOf E) : Prop :=
  (EuclideanSpace.sumEquivProd z.v).1 z.i = z.v (Sum.inl z.i)
end
section
structure JBAffineBallChartOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  c : E
  r : ℝ
  h : 0 < r
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBAffineBallChartFirstOf (z : JBAffineBallChartOf E) : E :=
  OpenPartialHomeomorph.univBall z.c z.r (0 : E)
noncomputable abbrev JBAffineBallChartSecondOf (z : JBAffineBallChartOf E) : E :=
  z.c
noncomputable abbrev JBAffineBallChartTest0Of (z : JBAffineBallChartOf E) : Prop :=
  (OpenPartialHomeomorph.unitBallBall z.c z.r z.h).target = Metric.ball z.c z.r
end
section
structure JBTwoMetricCopiesOf (E : Type) [MetricSpace E] where
  x : E
  y : E
  r : ℝ
  h : 0 < r
variable {E : Type} [MetricSpace E]
noncomputable abbrev JBTwoMetricCopiesFirstOf (z : JBTwoMetricCopiesOf E) : E :=
  Sum.elim id id (Sum.inl z.x : E ⊕ E)
noncomputable abbrev JBTwoMetricCopiesSecondOf (z : JBTwoMetricCopiesOf E) : E :=
  z.x
noncomputable abbrev JBTwoMetricCopiesTest0Of (z : JBTwoMetricCopiesOf E) : Prop :=
  Metric.glueDist (id : E → E) (id : E → E) z.r (Sum.inl z.x) (Sum.inl z.y) = dist z.x z.y
noncomputable abbrev JBTwoMetricCopiesTest1Of (z : JBTwoMetricCopiesOf E) : Prop :=
  Metric.Sum.dist (Sum.inr z.x : E ⊕ E) (Sum.inr z.y) = dist z.x z.y
end
section
structure JBAlternatingRestrictionOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : Fin 2 → ContinuousAlternatingMap ℝ E E (Fin 2)
  p : Submodule ℝ E
  h : ∀ i v, f i v ∈ p
  x : Fin 2 → E
  i : Fin 2
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBAlternatingRestrictionFirstOf (z : JBAlternatingRestrictionOf E) : E :=
  ContinuousAlternatingMap.pi (M' := fun _ => E) z.f z.x z.i
noncomputable abbrev JBAlternatingRestrictionSecondOf (z : JBAlternatingRestrictionOf E) : E :=
  z.f z.i z.x
noncomputable abbrev JBAlternatingRestrictionTest0Of (z : JBAlternatingRestrictionOf E) : Prop :=
  (ContinuousAlternatingMap.codRestrict (z.f z.i) z.p (z.h z.i) z.x).val = z.f z.i z.x
noncomputable abbrev JBAlternatingRestrictionTest1Of (z : JBAlternatingRestrictionOf E) : Prop :=
  ContinuousAlternatingMap.mk (z.f z.i).toContinuousMultilinearMap (z.f z.i).map_eq_zero_of_eq' z.x = z.f z.i z.x
end
section
structure JBComplexAlternatingOf (E : Type) [TopologicalSpace E] where
  f : ContinuousAlternatingMap ℂ (ℂ × ℂ) ℂ (Fin 2)
  x : Fin 2 → ℂ × ℂ
  g : ContinuousMap ℂ E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBComplexAlternatingFirstOf (z : JBComplexAlternatingOf E) : E :=
  z.g (ContinuousAlternatingMap.restrictScalars ℝ z.f z.x)
noncomputable abbrev JBComplexAlternatingSecondOf (z : JBComplexAlternatingOf E) : E :=
  z.g (z.f z.x)
noncomputable abbrev JBComplexAlternatingTest0Of (z : JBComplexAlternatingOf E) : Prop :=
  ‖ContinuousAlternatingMap.restrictScalarsLI ℝ z.f‖ = ‖z.f‖
noncomputable abbrev JBComplexAlternatingTest1Of (z : JBComplexAlternatingOf E) : Prop :=
  ContinuousAlternatingMap.restrictScalarsCLM ℝ z.f = ContinuousAlternatingMap.restrictScalars ℝ z.f
end
section
structure JBIsometricPostOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : E →L[ℝ] E
  g : E →ₗᵢ[ℝ] E
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBIsometricPostFirstOf (z : JBIsometricPostOf E) : E :=
  LinearIsometry.postcomp (σ₁₂ := RingHom.id ℝ) z.g z.f z.x
noncomputable abbrev JBIsometricPostSecondOf (z : JBIsometricPostOf E) : E :=
  z.g (z.f z.x)
noncomputable abbrev JBIsometricPostTest0Of (z : JBIsometricPostOf E) : Prop :=
  ‖LinearIsometry.postcomp (σ₁₂ := RingHom.id ℝ) z.g z.f‖ = ‖z.f‖
end
section
structure JBPullbackAbsoluteOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  v : AbsoluteValue ℝ ℝ
  f : ℤ →+* ℝ
  h : Function.Injective f
  n : ℤ
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBPullbackAbsoluteFirstOf (z : JBPullbackAbsoluteOf E) : E :=
  AbsoluteValue.comp z.v z.h z.n • z.x
noncomputable abbrev JBPullbackAbsoluteSecondOf (z : JBPullbackAbsoluteOf E) : E :=
  z.v (z.f z.n) • z.x
noncomputable abbrev JBPullbackAbsoluteTest0Of (z : JBPullbackAbsoluteOf E) : Prop :=
  AbsoluteValue.comp z.v z.h (z.n * z.n) = z.v (z.f z.n) * z.v (z.f z.n)
end
section
structure JBMeasureReconstructionOf (E : Type) [MeasurableSpace E] where
  μ : MeasureTheory.Measure E
  x : E
  s : Set E
  t : Set E
  h : s ⊆ t
variable {E : Type} [MeasurableSpace E]
noncomputable abbrev JBMeasureReconstructionPointOf (z : JBMeasureReconstructionOf E) : E :=
  z.x
noncomputable abbrev JBMeasureReconstructionTest0Of (z : JBMeasureReconstructionOf E) : Prop :=
  MeasureTheory.Measure.mk z.μ.toOuterMeasure z.μ.m_iUnion z.μ.trim_le z.s = MeasureTheory.OuterMeasure.mk z.μ.toOuterMeasure.measureOf z.μ.toOuterMeasure.empty z.μ.toOuterMeasure.mono z.μ.toOuterMeasure.iUnion_nat z.s
noncomputable abbrev JBMeasureReconstructionTest1Of (z : JBMeasureReconstructionOf E) : Prop :=
  (MeasureTheory.LevyProkhorov.ofMeasure (MeasureTheory.Measure.mk z.μ.toOuterMeasure z.μ.m_iUnion z.μ.trim_le)).toMeasure z.s ≤ z.μ z.t
end
section
structure JBJordanSampleOf (E : Type) [MeasurableSpace E] where
  j : MeasureTheory.JordanDecomposition E
  v : MeasureTheory.VectorMeasure E ℝ
  hv : v = j.toSignedMeasure
  x : E
  s : Set E
  t : Set E
  hs : MeasurableSet s
  ht : MeasurableSet t
  hd : Disjoint s t
variable {E : Type} [MeasurableSpace E]
noncomputable abbrev JBJordanSamplePointOf (z : JBJordanSampleOf E) : E :=
  z.x
noncomputable abbrev JBJordanSampleTest0Of (z : JBJordanSampleOf E) : Prop :=
  MeasureTheory.VectorMeasure.mk z.v.measureOf' z.v.empty' z.v.not_measurable' z.v.m_iUnion' (z.s ∪ z.t) = z.v z.s + z.v z.t
noncomputable abbrev JBJordanSampleTest1Of (z : JBJordanSampleOf E) : Prop :=
  (@MeasureTheory.JordanDecomposition.mk E _ z.j.posPart z.j.negPart z.j.posPart_finite z.j.negPart_finite z.j.mutuallySingular).toSignedMeasure = z.v
end
section
structure JBFiltrationSampleOf (E : Type) [MeasurableSpace E] where
  f : MeasureTheory.Filtration ℕ (inferInstance : MeasurableSpace E)
  i : ℕ
  j : ℕ
  h : i ≤ j
  s : Set E
  hs : @MeasurableSet E (f i) s
  x : E
variable {E : Type} [MeasurableSpace E]
noncomputable abbrev JBFiltrationSamplePointOf (z : JBFiltrationSampleOf E) : E :=
  z.x
noncomputable abbrev JBFiltrationSampleTest0Of (z : JBFiltrationSampleOf E) : Prop :=
  @MeasurableSet E (MeasureTheory.Filtration.mk z.f.seq z.f.mono' z.f.le' z.j) z.s
noncomputable abbrev JBFiltrationSampleTest1Of (z : JBFiltrationSampleOf E) : Prop :=
  (MeasurableSpace.DynkinSystem.mk (MeasurableSet : Set E → Prop) MeasurableSet.empty (fun h => h.compl) (fun _ h => MeasurableSet.iUnion h)).Has z.sᶜ ∧ @MeasurableSet E (MeasurableSpace.mk (MeasurableSet : Set E → Prop) MeasurableSet.empty (fun _ h => h.compl) (fun _ h => MeasurableSet.iUnion h)) z.sᶜ
end
section
structure JBBodySectionOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  s : Set E
  hc : Convex ℝ s
  hk : IsCompact s
  hn : s.Nonempty
  p : Submodule ℝ E
  hp : IsClosed (p : Set E)
  x : E
  y : E
  hx : x ∈ s
  hy : y ∈ s
  px : x ∈ p
  py : y ∈ p
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBBodySectionPointOf (z : JBBodySectionOf E) : E :=
  z.x
noncomputable abbrev JBBodySectionTest0Of (z : JBBodySectionOf E) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → a • z.x + b • z.y ∈ ConvexBody.mk z.s z.hc z.hk z.hn
noncomputable abbrev JBBodySectionTest1Of (z : JBBodySectionOf E) : Prop :=
  z.x + z.y ∈ ClosedSubmodule.mk z.p z.hp
end
section
structure JBEquivalenceComparisonOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : E ≃L[ℝ] E
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBEquivalenceComparisonFirstOf (z : JBEquivalenceComparisonOf E) : E :=
  ContinuousLinearEquiv.mk z.f.toLinearEquiv z.f.continuous z.f.symm.continuous z.x
noncomputable abbrev JBEquivalenceComparisonSecondOf (z : JBEquivalenceComparisonOf E) : E :=
  ContinuousAddEquiv.mk z.f.toLinearEquiv.toAddEquiv z.f.continuous z.f.symm.continuous z.x
noncomputable abbrev JBEquivalenceComparisonTest0Of (z : JBEquivalenceComparisonOf E) : Prop :=
  z.f.symm (ContinuousLinearEquiv.mk z.f.toLinearEquiv z.f.continuous z.f.symm.continuous z.x) = z.x
end
section
structure JBAffineIsometryComparisonOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : AffineIsometryEquiv ℝ E E
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBAffineIsometryComparisonFirstOf (z : JBAffineIsometryComparisonOf E) : E :=
  AffineIsometryEquiv.mk z.f.toAffineEquiv z.f.norm_map z.x
noncomputable abbrev JBAffineIsometryComparisonSecondOf (z : JBAffineIsometryComparisonOf E) : E :=
  AffineIsometry.mk z.f.toAffineEquiv.toAffineMap z.f.norm_map z.x
noncomputable abbrev JBAffineIsometryComparisonTest0Of (z : JBAffineIsometryComparisonOf E) : Prop :=
  (ContinuousAffineEquiv.mk z.f.toAffineEquiv z.f.continuous z.f.symm.continuous).symm (z.f z.x) = z.x
end
section
structure JBDilationAssemblyOf (E : Type) [MetricSpace E] where
  f : DilationEquiv E E
  x : E
variable {E : Type} [MetricSpace E]
noncomputable abbrev JBDilationAssemblyFirstOf (z : JBDilationAssemblyOf E) : E :=
  DilationEquiv.mk z.f.toEquiv z.f.edist_eq' z.x
noncomputable abbrev JBDilationAssemblySecondOf (z : JBDilationAssemblyOf E) : E :=
  Dilation.mk z.f z.f.edist_eq' z.x
noncomputable abbrev JBDilationAssemblyTest0Of (z : JBDilationAssemblyOf E) : Prop :=
  (DilationEquiv.mk z.f.toEquiv z.f.edist_eq').symm (z.f z.x) = z.x
end
section
structure JBObservedAlgebraIsoOf (E : Type) [TopologicalSpace E] where
  f : ContinuousAlgEquiv ℝ ℂ ℂ
  a : ℂ
  g : ContinuousMap ℂ E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBObservedAlgebraIsoFirstOf (z : JBObservedAlgebraIsoOf E) : E :=
  z.g (ContinuousAlgEquiv.mk z.f.toAlgEquiv z.f.continuous z.f.symm.continuous z.a)
noncomputable abbrev JBObservedAlgebraIsoSecondOf (z : JBObservedAlgebraIsoOf E) : E :=
  z.g (ContinuousAlgHom.mk z.f.toAlgEquiv.toAlgHom z.f.continuous z.a)
noncomputable abbrev JBObservedAlgebraIsoTest0Of (z : JBObservedAlgebraIsoOf E) : Prop :=
  ContinuousAlgHom.mk z.f.toAlgEquiv.toAlgHom z.f.continuous (z.a * z.a) = z.f z.a * z.f z.a
end
section
structure JBObservedMonoidsOf (E : Type) [TopologicalSpace E] where
  f : ContinuousAlgEquiv ℝ ℂ ℂ
  a : ℂ
  g : ContinuousMap ℂ E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBObservedMonoidsFirstOf (z : JBObservedMonoidsOf E) : E :=
  z.g (ContinuousMonoidHom.mk z.f.toAlgEquiv.toAlgHom.toMonoidHom z.f.continuous z.a)
noncomputable abbrev JBObservedMonoidsSecondOf (z : JBObservedMonoidsOf E) : E :=
  z.g (ContinuousAddMonoidHom.mk z.f.toAlgEquiv.toAlgHom.toAddMonoidHom z.f.continuous z.a)
noncomputable abbrev JBObservedMonoidsTest0Of (z : JBObservedMonoidsOf E) : Prop :=
  (ContinuousMulEquiv.mk z.f.toAlgEquiv.toMulEquiv z.f.continuous z.f.symm.continuous).symm (z.f z.a) = z.a
end
section
structure JBSchwartzBilinearOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : SchwartzMap E E
  b : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) E
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBSchwartzBilinearFirstOf (z : JBSchwartzBilinearOf E) : E :=
  ContinuousMultilinearMap.mk z.b.toMultilinearMap z.b.cont (fun _ => SchwartzMap.mk z.f z.f.smooth' z.f.decay' z.x)
noncomputable abbrev JBSchwartzBilinearSecondOf (z : JBSchwartzBilinearOf E) : E :=
  z.b (fun _ => z.f z.x)
noncomputable abbrev JBSchwartzBilinearTest0Of (z : JBSchwartzBilinearOf E) : Prop :=
  Continuous (fun x => z.b (fun _ => z.f x))
end
section
structure JBCocompactOpenOf (E : Type) [TopologicalSpace E] where
  f : CocompactMap E E
  h : IsOpenMap f
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBCocompactOpenFirstOf (z : JBCocompactOpenOf E) : E :=
  CocompactMap.mk z.f.toContinuousMap z.f.cocompact_tendsto' z.x
noncomputable abbrev JBCocompactOpenSecondOf (z : JBCocompactOpenOf E) : E :=
  ContinuousOpenMap.mk z.f.toContinuousMap z.h z.x
noncomputable abbrev JBCocompactOpenTest0Of (z : JBCocompactOpenOf E) : Prop :=
  IsOpen (Set.range (ContinuousOpenMap.mk z.f.toContinuousMap z.h))
end
section
structure JBAdditiveNormAssemblyOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  p : AddGroupNorm E
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBAdditiveNormAssemblyFirstOf (z : JBAdditiveNormAssemblyOf E) : E :=
  AddGroupSeminorm.mk z.p z.p.map_zero' z.p.add_le' z.p.neg' z.x • z.x
noncomputable abbrev JBAdditiveNormAssemblySecondOf (z : JBAdditiveNormAssemblyOf E) : E :=
  AddGroupNorm.mk z.p.toAddGroupSeminorm z.p.eq_zero_of_map_eq_zero' z.x • z.x
noncomputable abbrev JBAdditiveNormAssemblyTest0Of (z : JBAdditiveNormAssemblyOf E) : Prop :=
  AddGroupNorm.mk z.p.toAddGroupSeminorm z.p.eq_zero_of_map_eq_zero' z.x = 0 → z.x = 0
end
section
structure JBCompactOpenSectionOf (E : Type) [TopologicalSpace E] where
  s : Set E
  t : Set E
  hi : IsIrreducible s
  hc : IsClosed s
  hk : IsCompact t
  ho : IsOpen t
  x : E
  hs : x ∈ s
  ht : x ∈ t
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBCompactOpenSectionPointOf (z : JBCompactOpenSectionOf E) : E :=
  z.x
noncomputable abbrev JBCompactOpenSectionTest0Of (z : JBCompactOpenSectionOf E) : Prop :=
  IsCompact ((TopologicalSpace.CompactOpens.mk ⟨z.t,z.hk⟩ z.ho : Set E) ∩ (TopologicalSpace.IrreducibleCloseds.mk z.s z.hi z.hc : Set E))
noncomputable abbrev JBCompactOpenSectionTest1Of (z : JBCompactOpenSectionOf E) : Prop :=
  z.x ∈ (TopologicalSpace.CompactOpens.mk ⟨z.t,z.hk⟩ z.ho : Set E) ∩ (TopologicalSpace.IrreducibleCloseds.mk z.s z.hi z.hc : Set E)
end
/-- a tape and register for an instruction over a pointed alphabet and a label type -/
abbrev JBTapeWriteBeforeMove : Type _ := Σ A _L S : Type, Σ _a : Inhabited A, S × Turing.Tape A
noncomputable abbrev JBTapeWriteBeforeMoveProperty (x : JBTapeWriteBeforeMove) : Prop := by
  rcases x with ⟨A,L,S,h,v,t⟩
  exact letI := h; ∀ (f : A → S → A) (d : Turing.Dir), Turing.TM1.stepAux (Λ := L) (.write f (.move d .halt)) v t = ⟨none,v,(t.write (f t.1 v)).move d⟩
/-- a tape and register for an instruction over a pointed alphabet and a label type -/
abbrev JBTapeLoad : Type _ := Σ A _L S : Type, Σ _a : Inhabited A, S × Turing.Tape A
noncomputable abbrev JBTapeLoadProperty (x : JBTapeLoad) : Prop := by
  rcases x with ⟨A,L,S,h,v,t⟩
  exact letI := h; ∀ (f : A → S → S), Turing.TM1.stepAux (Λ := L) (.load f .halt) v t = ⟨none,f t.1 v,t⟩
/-- a tape and register for an instruction over a pointed alphabet and a label type -/
abbrev JBTapeTest : Type _ := Σ A _L S : Type, Σ _a : Inhabited A, S × Turing.Tape A
noncomputable abbrev JBTapeTestProperty (x : JBTapeTest) : Prop := by
  rcases x with ⟨A,L,S,h,v,t⟩
  exact letI := h; ∀ (p : A → S → Bool) (x y : Turing.TM1.Stmt A L S), Turing.TM1.stepAux (.branch p x y) v t = cond (p t.1 v) (Turing.TM1.stepAux x v t) (Turing.TM1.stepAux y v t)
/-- a stack machine register and family of stacks indexed by a type with decidable equality -/
abbrev JBStackPush : Type _ := Σ K _L S : Type, Σ _d : DecidableEq K, Σ A : K → Type, S × (∀ k, List (A k))
noncomputable abbrev JBStackPushProperty (x : JBStackPush) : Prop := by
  rcases x with ⟨K,L,S,h,A,v,t⟩
  exact letI := h; ∀ (k : K) (f : S → A k), Turing.TM2.stepAux (Λ := L) (.push k f .halt) v t = ⟨none,v,Function.update t k (f v :: t k)⟩
/-- a stack machine register and family of stacks indexed by a type with decidable equality -/
abbrev JBStackPeek : Type _ := Σ K _L S : Type, Σ _d : DecidableEq K, Σ A : K → Type, S × (∀ k, List (A k))
noncomputable abbrev JBStackPeekProperty (x : JBStackPeek) : Prop := by
  rcases x with ⟨K,L,S,h,A,v,t⟩
  exact letI := h; ∀ (k : K) (f : S → Option (A k) → S), Turing.TM2.stepAux (Λ := L) (.peek k f .halt) v t = ⟨none,f v (t k).head?,t⟩
/-- a stack machine register and family of stacks indexed by a type with decidable equality -/
abbrev JBStackPop : Type _ := Σ K _L S : Type, Σ _d : DecidableEq K, Σ A : K → Type, S × (∀ k, List (A k))
noncomputable abbrev JBStackPopProperty (x : JBStackPop) : Prop := by
  rcases x with ⟨K,L,S,h,A,v,t⟩
  exact letI := h; ∀ (k : K) (f : S → Option (A k) → S), Turing.TM2.stepAux (Λ := L) (.pop k f .halt) v t = ⟨none,f v (t k).head?,Function.update t k (t k).tail⟩
/-- a stack machine register and family of stacks indexed by a type with decidable equality -/
abbrev JBStackJump : Type _ := Σ K _L S : Type, Σ _d : DecidableEq K, Σ A : K → Type, S × (∀ k, List (A k))
noncomputable abbrev JBStackJumpProperty (x : JBStackJump) : Prop := by
  rcases x with ⟨K,L,S,h,A,v,t⟩
  exact letI := h; ∀ (f : S → S) (g : S → L), Turing.TM2.stepAux (.load f (.goto g)) v t = ⟨some (g (f v)),f v,t⟩
/-- a stack machine register and family of stacks indexed by a type with decidable equality -/
abbrev JBStackBranch : Type _ := Σ K _L S : Type, Σ _d : DecidableEq K, Σ A : K → Type, S × (∀ k, List (A k))
noncomputable abbrev JBStackBranchProperty (x : JBStackBranch) : Prop := by
  rcases x with ⟨K,L,S,h,A,v,t⟩
  exact letI := h; ∀ (p : S → Bool) (x y : Turing.TM2.Stmt A L S), Turing.TM2.stepAux (.branch p x y) v t = cond (p v) (Turing.TM2.stepAux x v t) (Turing.TM2.stepAux y v t)
/-- an alphabet map taking the blank symbol to the blank symbol -/
abbrev JBPointedAlphabetAction : Type _ := Σ A B : Type, Σ _a : Inhabited A, Σ _b : Inhabited B, {f : A → B // f default = default}
noncomputable abbrev JBPointedAlphabetActionProperty (x : JBPointedAlphabetAction) : Prop := by
  rcases x with ⟨A,B,h,i,f,p⟩
  exact letI := h; letI := i; ∀ (a : A) (d : Turing.Dir), let g := Turing.PointedMap.mk f p; Turing.TM0.Stmt.map g (.write a) = .write (f a) ∧ Turing.TM0.Stmt.map g (.move d) = .move d
/-- a transition rule together with initial and accepting states -/
abbrev JBDeterministicLetter : Type _ := Σ A S : Type, (S → A → S) × S × Set S
noncomputable abbrev JBDeterministicLetterProperty (x : JBDeterministicLetter) : Prop := by
  rcases x with ⟨A,S,f,s,t⟩
  exact ∀ a, (DFA.mk f s t).eval [a] = f s a
/-- a transition rule together with initial and accepting states -/
abbrev JBNondeterministicLetter : Type _ := Σ A S : Type, (S → A → Set S) × Set S × Set S
noncomputable abbrev JBNondeterministicLetterProperty (x : JBNondeterministicLetter) : Prop := by
  rcases x with ⟨A,S,f,s,t⟩
  exact ∀ a, (NFA.mk f s t).eval [a] = ⋃ x ∈ s, f x a
/-- a transition rule together with initial and accepting states -/
abbrev JBSilentLetter : Type _ := Σ A S : Type, (S → Option A → Set S) × Set S × Set S
noncomputable abbrev JBSilentLetterProperty (x : JBSilentLetter) : Prop := by
  rcases x with ⟨A,S,f,s,t⟩
  exact ∀ a, let m := εNFA.mk f s t; m.eval [a] = ⋃ x ∈ m.εClosure s, m.εClosure (f x (some a))
/-- a label for a binary search tree -/
abbrev JBSingletonSearchTree : Type _ := Σ A : Type, A
noncomputable abbrev JBSingletonSearchTreeProperty (x : JBSingletonSearchTree) : Prop := by
  rcases x with ⟨A,a⟩
  exact Ordnode.node 1 Ordnode.nil a Ordnode.nil = Ordnode.singleton a ∧ (Ordnode.singleton a).size = 1
/-- left and right trees and a root label -/
abbrev JBCachedSearchTree : Type _ := Σ A : Type, Ordnode A × A × Ordnode A
noncomputable abbrev JBCachedSearchTreeProperty (x : JBCachedSearchTree) : Prop := by
  rcases x with ⟨A,l,a,r⟩
  exact (Ordnode.node (l.size + r.size + 1) l a r).size = l.size + r.size + 1
/-- a positive integer in binary notation -/
abbrev JBPositiveBinaryExtension : Type _ := PosNum
noncomputable abbrev JBPositiveBinaryExtensionProperty (x : JBPositiveBinaryExtension) : Prop := by
  rcases x with x
  exact (castPosNum (PosNum.bit1 x) : ℕ) = castPosNum x + castPosNum x + 1 ∧ (castZNum (ZNum.pos x) : ℤ) = castPosNum x
/-- a bit selecting a constant sign extension -/
abbrev JBBinaryZeroCode : Type _ := Bool
noncomputable abbrev JBBinaryZeroCodeProperty (x : JBBinaryZeroCode) : Prop := by
  rcases x with x
  exact (SNum.zero x).head = x ∧ (SNum.zero x).tail = SNum.zero x
/-- a low bit and a most significant bit -/
abbrev JBSignedDigitHead : Type _ := Bool × Bool
noncomputable abbrev JBSignedDigitHeadProperty (x : JBSignedDigitHead) : Prop := by
  rcases x with ⟨a,b⟩
  exact (NzsNum.bit a (NzsNum.msb b)).head = a ∧ (NzsNum.bit a (NzsNum.msb b)).tail = SNum.nz (NzsNum.msb b)
noncomputable abbrev JBUnsignedSignedCasesProperty (x : BinaryUnsigned) : Prop := by
  rcases x with x
  exact (x = Num.zero ∧ x.toZNum = ZNum.zero ∧ (castNum x : ℕ) = 0) ∨ ∃ p, x = Num.pos p ∧ x.toZNum = ZNum.pos p
/-- a structure for a first order language -/
abbrev JBLogicalHom : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ M : Type, L.Structure M
noncomputable abbrev JBLogicalHomProperty (x : JBLogicalHom) : Prop := by
  rcases x with ⟨L,M,s⟩
  exact letI := s; ∀ x : M, (FirstOrder.Language.Hom.mk (L := L) (id : M → M) (by intros; rfl) (by intros; assumption)) x = x
/-- a structure for a first order language -/
abbrev JBLogicalEmbedding : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ M : Type, L.Structure M
noncomputable abbrev JBLogicalEmbeddingProperty (x : JBLogicalEmbedding) : Prop := by
  rcases x with ⟨L,M,s⟩
  exact letI := s; ∀ x : M, (FirstOrder.Language.Embedding.mk (L := L) (Function.Embedding.refl M) (by intros; rfl) (by intros; rfl)) x = x
/-- a structure for a first order language -/
abbrev JBLogicalIsomorphism : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ M : Type, L.Structure M
noncomputable abbrev JBLogicalIsomorphismProperty (x : JBLogicalIsomorphism) : Prop := by
  rcases x with ⟨L,M,s⟩
  exact letI := s; ∀ x : M, (FirstOrder.Language.Equiv.mk (L := L) (Equiv.refl M) (by intros; rfl) (by intros; rfl)) x = x
/-- a structure for a first order language -/
abbrev JBLogicalElementary : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ M : Type, L.Structure M
noncomputable abbrev JBLogicalElementaryProperty (x : JBLogicalElementary) : Prop := by
  rcases x with ⟨L,M,s⟩
  exact letI := s; ∀ x : M, (FirstOrder.Language.ElementaryEmbedding.mk (L := L) (id : M → M) (by intros; rfl)) x = x
/-- a subset closed under every function symbol of a first order structure -/
abbrev JBLogicalSubuniverse : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ M : Type, Σ _s : L.Structure M, {u : Set M // ∀ {n}, ∀ f : L.Functions n, FirstOrder.Language.ClosedUnder f u}
noncomputable abbrev JBLogicalSubuniverseProperty (x : JBLogicalSubuniverse) : Prop := by
  rcases x with ⟨L,M,s,u,h⟩
  exact letI := s; ∀ x, x ∈ FirstOrder.Language.Substructure.mk (L := L) u h ↔ x ∈ u
/-- a substructure whose inclusion is elementary -/
abbrev JBLogicalElementaryCarrier : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ M : Type, Σ _s : L.Structure M, {u : L.Substructure M // u.IsElementary}
noncomputable abbrev JBLogicalElementaryCarrierProperty (x : JBLogicalElementaryCarrier) : Prop := by
  rcases x with ⟨L,M,s,u,h⟩
  exact letI := s; ∀ x, x ∈ FirstOrder.Language.ElementarySubstructure.mk u h ↔ x ∈ u
/-- an isomorphism between substructures of two structures for a common language -/
abbrev JBLogicalPartialDomain : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ M N : Type, Σ _s : L.Structure M, Σ _t : L.Structure N, Σ u : L.Substructure M, Σ v : L.Substructure N, L.Equiv u v
noncomputable abbrev JBLogicalPartialDomainProperty (x : JBLogicalPartialDomain) : Prop := by
  rcases x with ⟨L,M,N,s,t,u,v,e⟩
  exact letI := s; letI := t; let p := FirstOrder.Language.PartialEquiv.mk u v e; p.dom = u ∧ p.cod = v
/-- the function and relation symbols grouped by arity -/
abbrev JBLogicalSignature : Type _ := (ℕ → Type) × (ℕ → Type)
noncomputable abbrev JBLogicalSignatureProperty (x : JBLogicalSignature) : Prop := by
  rcases x with ⟨F,R⟩
  exact ∀ n, (FirstOrder.Language.mk F R).Functions n = F n ∧ (FirstOrder.Language.mk F R).Relations n = R n
/-- a first order language -/
abbrev JBLogicalSymbolIdentity : Type _ := FirstOrder.Language.{0,0}
noncomputable abbrev JBLogicalSymbolIdentityProperty (x : JBLogicalSymbolIdentity) : Prop := by
  rcases x with x
  exact let h := FirstOrder.Language.LHom.mk (L := x) (L' := x) (fun {_} => id) (fun {_} => id); let e := FirstOrder.Language.LEquiv.mk h h rfl rfl; ∀ n (f : x.Functions n) (r : x.Relations n), e.toLHom.onFunction f = f ∧ e.toLHom.onRelation r = r
/-- a binary relation symbol of a first order language -/
abbrev JBOrderSignatureSymbol : Type _ := Σ L : FirstOrder.Language.{0,0}, L.Relations 2
noncomputable abbrev JBOrderSignatureSymbolProperty (x : JBOrderSignatureSymbol) : Prop := by
  rcases x with ⟨L,r⟩
  exact (FirstOrder.Language.IsOrdered.mk (L := L) r).leSymb = r
/-- a sequence of finite subsets each contained in the next -/
abbrev JBExhaustiveStages : Type _ := Σ A : Type, {f : ℕ → Set A // (∀ n, Finite (f n)) ∧ ∀ n, f n ⊆ f (n+1)}
noncomputable abbrev JBExhaustiveStagesProperty (x : JBExhaustiveStages) : Prop := by
  rcases x with ⟨A,f,h,i⟩
  exact ∀ n, (Set.FiniteExhaustion.mk f h i rfl) n = f n
/-- a bijection to a finite index type and decidable equality on the source -/
abbrev JBFiniteEnumerationValues : Type _ := Σ A : Type, Σ n : ℕ, (A ≃ Fin n) × DecidableEq A
noncomputable abbrev JBFiniteEnumerationValuesProperty (x : JBFiniteEnumerationValues) : Prop := by
  rcases x with ⟨A,n,e,h⟩
  exact letI := h; ∀ x, (FinEnum.mk n e).equiv x = e x
/-- a type with a well ordering relation -/
abbrev JBWellOrderPresentation : Type _ := Σ A : Type, {r : A → A → Prop // IsWellOrder A r}
noncomputable abbrev JBWellOrderPresentationProperty (x : JBWellOrderPresentation) : Prop := by
  rcases x with ⟨A,r,h⟩
  exact (WellOrder.mk A r h).r = r
/-- a family of pre sets indexed by a small type -/
abbrev JBPreSetFamily : Type _ := Σ A : Type, A → PSet.{0}
noncomputable abbrev JBPreSetFamilyProperty (x : JBPreSetFamily) : Prop := by
  rcases x with ⟨A,f⟩
  exact ∀ i, (PSet.mk A f).Func i = f i
/-- a format with an exponent and significand satisfying its finite range condition -/
abbrev JBFiniteFloatPattern : Type _ := Σ c : FP.FloatCfg, Σ e : ℤ, Σ m : ℕ, PLift (@FP.ValidFinite c e m)
noncomputable abbrev JBFiniteFloatPatternProperty (x : JBFiniteFloatPattern) : Prop := by
  rcases x with ⟨c,e,m,⟨h⟩⟩
  exact letI := c; ∀ s, (FP.Float.finite s e m h).isFinite = true
/-- a positive precision and an exponent bound at least as large -/
abbrev JBExceptionalFloatPattern : Type _ := Σ p q : ℕ, PLift (0 < p ∧ p ≤ q)
noncomputable abbrev JBExceptionalFloatPatternProperty (x : JBExceptionalFloatPattern) : Prop := by
  rcases x with ⟨p,q,⟨h,i⟩⟩
  exact letI := FP.FloatCfg.mk p q h i; ∀ s, (FP.Float.inf s).isFinite = false ∧ FP.Float.nan.isFinite = false
/-- a first order language -/
abbrev JBSingletonInterpretation : Type _ := FirstOrder.Language.{0,0}
noncomputable abbrev JBSingletonInterpretationProperty (x : JBSingletonInterpretation) : Prop := by
  rcases x with x
  exact let m := FirstOrder.Language.Structure.mk (L := x) (M := Unit) (fun {_} _ _ => ()) (fun {_} _ _ => True); ∀ n (f : x.Functions n) (r : x.Relations n) (v : Fin n → Unit), m.funMap f v = () ∧ m.RelMap r v
/-- a nonempty structure satisfying the given first order theory -/
abbrev JBBundledTheoryCarrier : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ T : L.Theory, Σ M : Type, Σ _s : L.Structure M, PLift (T.Model M) × PLift (Nonempty M)
noncomputable abbrev JBBundledTheoryCarrierProperty (x : JBBundledTheoryCarrier) : Prop := by
  rcases x with ⟨L,T,M,s,⟨h⟩,⟨i⟩⟩
  exact letI := s; letI := h; letI := i; (FirstOrder.Language.Theory.ModelType.mk (T := T) M).Carrier = M
/-- a pattern containing a variable position -/
abbrev JBLineVariableIndices : Type _ := Σ A I : Type, {f : I → Option A // ∃ i, f i = none}
noncomputable abbrev JBLineVariableIndicesProperty (x : JBLineVariableIndices) : Prop := by
  rcases x with ⟨A,I,f,h⟩
  exact ∀ a i, f i = none → Combinatorics.Line.mk f h a i = a
/-- a pattern of constants and parameters containing every parameter -/
abbrev JBSubspaceVariableIndices : Type _ := Σ A I J : Type, {f : I → A ⊕ J // ∀ j, ∃ i, f i = Sum.inr j}
noncomputable abbrev JBSubspaceVariableIndicesProperty (x : JBSubspaceVariableIndices) : Prop := by
  rcases x with ⟨A,I,J,f,h⟩
  exact ∀ (a : J → A) i j, f i = Sum.inr j → Combinatorics.Subspace.mk f h a i = a j
/-- a combinatorial line on an alphabet extended by a blank and a color -/
abbrev JBConstantLineColor : Type _ := Σ A I K : Type, Combinatorics.Line (Option A) I × K
noncomputable abbrev JBConstantLineColorProperty (x : JBConstantLineColor) : Prop := by
  rcases x with ⟨A,I,K,l,c⟩
  exact (Combinatorics.Line.AlmostMono.mk (C := fun _ => c) l c (fun _ => rfl)).color = c
/-- a set of vertices and a type of edge labels -/
abbrev JBGraphEmptyIncidences : Type _ := Σ V _E : Type, Set V
noncomputable abbrev JBGraphEmptyIncidencesProperty (x : JBGraphEmptyIncidences) : Prop := by
  rcases x with ⟨V,E,s⟩
  exact let G := Graph.mk s (fun (_ : E) _ _ => False) ∅ (by simp) (by simp) (by simp) (by simp); G.vertexSet = s ∧ G.edgeSet = ∅
/-- an injective homomorphism of simple graphs -/
abbrev JBSimpleGraphCopyValues : Type _ := Σ V W : Type, Σ G : SimpleGraph V, Σ H : SimpleGraph W, {f : SimpleGraph.Hom G H // Function.Injective f}
noncomputable abbrev JBSimpleGraphCopyValuesProperty (x : JBSimpleGraphCopyValues) : Prop := by
  rcases x with ⟨V,W,G,H,f,h⟩
  exact ∀ x, SimpleGraph.Copy.mk f h x = f x
/-- a subset of the boundary positions containing both endpoints -/
abbrev JBCompositionBoundaryRecovery : Type _ := Σ n : ℕ, {s : Finset (Fin n.succ) // 0 ∈ s ∧ Fin.last n ∈ s}
noncomputable abbrev JBCompositionBoundaryRecoveryProperty (x : JBCompositionBoundaryRecovery) : Prop := by
  rcases x with ⟨n,s,h,i⟩
  exact (CompositionAsSet.mk s h i).boundaries = s
/-- a sequence with equally many up and down steps and no prefix having more down steps -/
abbrev JBDyckWordSteps : Type _ := {l : List DyckStep // l.count DyckStep.U = l.count DyckStep.D ∧ ∀ i, (l.take i).count DyckStep.D ≤ (l.take i).count DyckStep.U}
noncomputable abbrev JBDyckWordStepsProperty (x : JBDyckWordSteps) : Prop := by
  rcases x with ⟨l,h,i⟩
  exact (DyckWord.mk l h i).toList = l
section
open CategoryTheory
structure JQOrderedRingIsomorphismData where
  R : Type
  S : Type
  [r : Ring R]
  [s : Ring S]
  [a : PartialOrder R]
  [b : PartialOrder S]
  e : R ≃+* S
  h : ∀ {i j : R}, e i ≤ e j ↔ i ≤ j
  y : S
/-- Ordered ring isomorphism diagram. -/
noncomputable abbrev JQOrderedRingIsomorphismInput : Type 1 :=
  JQOrderedRingIsomorphismData
noncomputable abbrev JQOrderedRingIsomorphismLaw0 (x : JQOrderedRingIsomorphismInput) : Prop := letI := x.r; letI := x.s; letI := x.a; letI := x.b; (OrderRingIso.mk x.e x.h).symm x.y = (OrderAddMonoidIso.mk x.e.toAddEquiv x.h).symm x.y
noncomputable abbrev JQOrderedRingIsomorphismLaw1 (x : JQOrderedRingIsomorphismInput) : Prop := letI := x.r; letI := x.s; letI := x.a; letI := x.b; (OrderRingIso.mk x.e x.h).symm x.y = (OrderMonoidIso.mk x.e.toMulEquiv x.h).symm x.y
end
section
open CategoryTheory
structure JQOrderedRingMorphismData where
  R : Type
  S : Type
  [r : Ring R]
  [s : Ring S]
  [a : PartialOrder R]
  [b : PartialOrder S]
  f : R →+* S
  h : Monotone f
  y : R
  z : R
/-- Monotone ring homomorphism diagram. -/
noncomputable abbrev JQOrderedRingMorphismInput : Type 1 :=
  JQOrderedRingMorphismData
noncomputable abbrev JQOrderedRingMorphismLaw0 (x : JQOrderedRingMorphismInput) : Prop := letI := x.r; letI := x.s; letI := x.a; letI := x.b; OrderRingHom.mk x.f x.h (x.y + x.z) = OrderAddMonoidHom.mk x.f.toAddMonoidHom x.h x.y + x.f x.z
noncomputable abbrev JQOrderedRingMorphismLaw1 (x : JQOrderedRingMorphismInput) : Prop := letI := x.r; letI := x.s; letI := x.a; letI := x.b; OrderRingHom.mk x.f x.h (x.y * x.z) = OrderMonoidHom.mk x.f.toMonoidHom x.h x.y * x.f x.z
end
section
open CategoryTheory
structure JQOrderedZeroProductData where
  R : Type
  S : Type
  [r : MonoidWithZero R]
  [s : MonoidWithZero S]
  [a : PartialOrder R]
  [b : PartialOrder S]
  f : ZeroHom R S
  h : Monotone f
  u : f 1 = 1
  k : ∀ y z, f (y * z) = f y * f z
  y : R
  z : R
/-- Monotone multiplicative extension diagram. -/
noncomputable abbrev JQOrderedZeroProductInput : Type 1 :=
  JQOrderedZeroProductData
noncomputable abbrev JQOrderedZeroProductLaw0 (x : JQOrderedZeroProductInput) : Prop := letI := x.r; letI := x.s; letI := x.a; letI := x.b; OrderMonoidWithZeroHom.mk (MonoidWithZeroHom.mk x.f x.u x.k) x.h (x.y * x.z) = x.f x.y * x.f x.z
end
section
open CategoryTheory
structure JQAffineAssemblyData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  e : M ≃ M
  f : M →ₗ[R] M
  g : M → M
  l : Function.LeftInverse g f
  rgt : Function.RightInverse g f
  h : ∀ p v, e (v + p) = f v + e p
  y : M
  z : M
/-- Invertible affine data diagram. -/
noncomputable abbrev JQAffineAssemblyInput : Type 1 :=
  JQAffineAssemblyData
noncomputable abbrev JQAffineAssemblyLaw0 (x : JQAffineAssemblyInput) : Prop := letI := x.r; letI := x.m; letI := x.u; (AffineEquiv.mk x.e (LinearEquiv.mk x.f x.g x.l x.rgt) x.h).symm (AffineMap.mk x.e x.f x.h x.y) = x.y
noncomputable abbrev JQAffineAssemblyLaw1 (x : JQAffineAssemblyInput) : Prop := letI := x.r; letI := x.m; letI := x.u; AddActionHom.mk (φ := ⇑x.f) x.e (fun v p => x.h p v) (x.z + x.y) = x.f x.z + AffineMap.mk x.e x.f x.h x.y
end
section
open CategoryTheory
structure JQEquivariantSemiringData where
  G : Type
  H : Type
  [g : Monoid G]
  [hG : Monoid H]
  R : Type
  S : Type
  [r : Semiring R]
  [s : Semiring S]
  [a : MulSemiringAction G R]
  [b : MulSemiringAction H S]
  φ : G →* H
  f : R →+* S
  h : ∀ t y, f (t • y) = φ t • f y
  t : G
  y : R
  z : R
/-- Equivariant semiring map diagram. -/
noncomputable abbrev JQEquivariantSemiringInput : Type 1 :=
  JQEquivariantSemiringData
noncomputable abbrev JQEquivariantSemiringLaw0 (x : JQEquivariantSemiringInput) : Prop := letI := x.g; letI := x.hG; letI := x.r; letI := x.s; letI := x.a; letI := x.b; MulSemiringActionHom.mk (φ := x.φ) (DistribMulActionHom.mk (φ := x.φ) (MulActionHom.mk (φ := ⇑x.φ) x.f x.h) x.f.map_zero (map_add x.f)) x.f.map_one (map_mul x.f) (x.t • (x.y * x.z)) = x.φ x.t • MulDistribMulActionHom.mk (φ := x.φ) (MulActionHom.mk (φ := ⇑x.φ) x.f x.h) x.f.map_one (map_mul x.f) (x.y * x.z)
noncomputable abbrev JQEquivariantSemiringLaw1 (x : JQEquivariantSemiringInput) : Prop := letI := x.g; letI := x.hG; letI := x.r; letI := x.s; letI := x.a; letI := x.b; DistribMulActionHom.mk (φ := x.φ) (MulActionHom.mk (φ := ⇑x.φ) x.f x.h) x.f.map_zero (map_add x.f) (x.t • (x.y + x.z)) = x.φ x.t • x.f (x.y + x.z)
end
section
open CategoryTheory
structure JQStableAdditiveCarrierData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  S : AddSubmonoid M
  h : ∀ c : R, ∀ {y : M}, y ∈ S → c • y ∈ S
  y : M
  z : M
/-- Scalar stable additive submonoid diagram. -/
noncomputable abbrev JQStableAdditiveCarrierInput : Type 1 :=
  JQStableAdditiveCarrierData
noncomputable abbrev JQStableAdditiveCarrierLaw0 (x : JQStableAdditiveCarrierInput) : Prop := letI := x.r; letI := x.m; letI := x.u; ∀ a b : x.R, x.y ∈ x.S → x.z ∈ x.S → a • x.y + b • x.z ∈ Submodule.mk (R := x.R) x.S x.h
noncomputable abbrev JQStableAdditiveCarrierLaw1 (x : JQStableAdditiveCarrierInput) : Prop := letI := x.r; letI := x.m; letI := x.u; x.y ∈ Submodule.mk (R := x.R) x.S x.h ↔ x.y ∈ SubMulAction.mk (R := x.R) (x.S : Set x.M) x.h
end
section
open CategoryTheory
structure JQClosedNonunitalCarrierData where
  R : Type
  [r : CommRing R]
  A : Type
  [a : Ring A]
  [u : Algebra R A]
  [t : StarRing A]
  S : AddSubmonoid A
  m : ∀ {a b : A}, a ∈ S → b ∈ S → a * b ∈ S
  n : ∀ {a : A}, a ∈ S → -a ∈ S
  uS : ∀ c : R, ∀ {a : A}, a ∈ S → c • a ∈ S
  k : ∀ {a : A}, a ∈ S → star a ∈ S
  y : S
  z : S
/-- Nonunital star subalgebra closure diagram. -/
noncomputable abbrev JQClosedNonunitalCarrierInput : Type 1 :=
  JQClosedNonunitalCarrierData
noncomputable abbrev JQClosedNonunitalCarrierLaw0 (x : JQClosedNonunitalCarrierInput) : Prop := letI := x.r; letI := x.a; letI := x.u; letI := x.t; -(x.y.val * x.z.val) ∈ NonUnitalSubring.mk (NonUnitalSubsemiring.mk x.S x.m) x.n
noncomputable abbrev JQClosedNonunitalCarrierLaw1 (x : JQClosedNonunitalCarrierInput) : Prop := letI := x.r; letI := x.a; letI := x.u; letI := x.t; star x.y.val ∈ NonUnitalStarSubsemiring.mk (NonUnitalSubsemiring.mk x.S x.m) x.k
noncomputable abbrev JQClosedNonunitalCarrierLaw2 (x : JQClosedNonunitalCarrierInput) : Prop := letI := x.r; letI := x.a; letI := x.u; letI := x.t; ∀ c : x.R, c • star x.y.val ∈ NonUnitalStarSubalgebra.mk (NonUnitalSubalgebra.mk (R := x.R) (NonUnitalSubsemiring.mk x.S x.m) x.uS) x.k
end
section
open CategoryTheory
structure JQClosedStarCarrierData where
  R : Type
  [r : CommRing R]
  A : Type
  [a : Ring A]
  [u : Algebra R A]
  [sr : StarRing R]
  [sa : StarRing A]
  [t : StarModule R A]
  S : Subalgebra R A
  h : ∀ {y : A}, y ∈ S → star y ∈ S
  y : S
/-- Star stable subalgebra diagram. -/
noncomputable abbrev JQClosedStarCarrierInput : Type 1 :=
  JQClosedStarCarrierData
noncomputable abbrev JQClosedStarCarrierLaw0 (x : JQClosedStarCarrierInput) : Prop := letI := x.r; letI := x.a; letI := x.u; letI := x.sr; letI := x.sa; letI := x.t; star x.y.val ∈ StarSubsemiring.mk x.S.toSubsemiring x.h
noncomputable abbrev JQClosedStarCarrierLaw1 (x : JQClosedStarCarrierInput) : Prop := letI := x.r; letI := x.a; letI := x.u; letI := x.sr; letI := x.sa; letI := x.t; ∀ c : x.R, c • star x.y.val ∈ StarSubalgebra.mk x.S x.h
end
section
open CategoryTheory
structure JQAdjointStabilityData where
  R : Type
  [r : CommRing R]
  L : Type
  [l : LieRing L]
  [u : LieAlgebra R L]
  S : Submodule R L
  h : ∀ {a b : L}, b ∈ S → ⁅a,b⁆ ∈ S
  y : S
  z : S
/-- Adjoint invariant submodule diagram. -/
noncomputable abbrev JQAdjointStabilityInput : Type 1 :=
  JQAdjointStabilityData
noncomputable abbrev JQAdjointStabilityLaw0 (x : JQAdjointStabilityInput) : Prop := letI := x.r; letI := x.l; letI := x.u; ⁅x.y.val,x.z.val⁆ ∈ LieSubalgebra.mk x.S (fun _ hz => x.h hz)
noncomputable abbrev JQAdjointStabilityLaw1 (x : JQAdjointStabilityInput) : Prop := letI := x.r; letI := x.l; letI := x.u; ∀ a : x.L, ⁅a,x.y.val⁆ ∈ LieSubmodule.mk (L := x.L) x.S x.h
end
section
open CategoryTheory
structure JQAssembledIntertwinerData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  G : Type
  [g : Monoid G]
  ρ : Representation R G M
  σ : Representation R G M
  f : M →ₗ[R] M
  h : ∀ t, f ∘ₗ ρ t = σ t ∘ₗ f
  j : M → M
  l : Function.LeftInverse j f
  k : Function.RightInverse j f
  y : M
  t : G
/-- Invertible intertwiner diagram. -/
noncomputable abbrev JQAssembledIntertwinerInput : Type 1 :=
  JQAssembledIntertwinerData
noncomputable abbrev JQAssembledIntertwinerLaw0 (x : JQAssembledIntertwinerInput) : Prop := letI := x.r; letI := x.m; letI := x.u; letI := x.g; Representation.IntertwiningMap.mk (ρ := x.ρ) (σ := x.σ) x.f x.h (x.ρ x.t x.y) = x.σ x.t (x.f x.y)
noncomputable abbrev JQAssembledIntertwinerLaw1 (x : JQAssembledIntertwinerInput) : Prop := letI := x.r; letI := x.m; letI := x.u; letI := x.g; (Representation.Equiv.mk' (Representation.IntertwiningMap.mk (ρ := x.ρ) (σ := x.σ) x.f x.h) x.j x.l x.k).symm (x.f x.y) = x.y
end
section
open CategoryTheory
structure JQStarEquivalenceData where
  R : Type
  [r : CommRing R]
  A : Type
  [a : Ring A]
  [u : Algebra R A]
  [s : StarRing A]
  e : A ≃+* A
  h : ∀ a, e (star a) = star (e a)
  k : ∀ c : R, ∀ a, e (c • a) = c • e a
  y : A
/-- Star compatible ring equivalence diagram. -/
noncomputable abbrev JQStarEquivalenceInput : Type 1 :=
  JQStarEquivalenceData
noncomputable abbrev JQStarEquivalenceLaw0 (x : JQStarEquivalenceInput) : Prop := letI := x.r; letI := x.a; letI := x.u; letI := x.s; (StarAlgEquiv.mk (R := x.R) (StarRingEquiv.mk x.e x.h) x.k).symm x.y = (StarMulEquiv.mk x.e.toMulEquiv x.h).symm x.y
noncomputable abbrev JQStarEquivalenceLaw1 (x : JQStarEquivalenceInput) : Prop := letI := x.r; letI := x.a; letI := x.u; letI := x.s; (StarRingEquiv.mk x.e x.h).symm (star (x.e x.y)) = star x.y
end
section
open CategoryTheory
structure JQStarMorphismData where
  R : Type
  [r : CommRing R]
  A : Type
  [a : Ring A]
  [u : Algebra R A]
  [s : StarRing A]
  f : A →ₐ[R] A
  h : ∀ a, f (star a) = star (f a)
  y : A
/-- Star compatible algebra map diagram. -/
noncomputable abbrev JQStarMorphismInput : Type 1 :=
  JQStarMorphismData
noncomputable abbrev JQStarMorphismLaw0 (x : JQStarMorphismInput) : Prop := letI := x.r; letI := x.a; letI := x.u; letI := x.s; StarAlgHom.mk x.f x.h (star x.y) = star (StarMonoidHom.mk x.f.toRingHom.toMonoidHom x.h x.y)
noncomputable abbrev JQStarMorphismLaw1 (x : JQStarMorphismInput) : Prop := letI := x.r; letI := x.a; letI := x.u; letI := x.s; NonUnitalStarRingHom.mk x.f.toRingHom.toNonUnitalRingHom x.h (star x.y) = star (x.f x.y)
end
section
open CategoryTheory
structure JQStarWithoutUnitData where
  R : Type
  [r : CommRing R]
  A : Type
  [a : Ring A]
  [u : Algebra R A]
  [s : StarRing A]
  f : DistribMulActionHom (MonoidHom.id R) A A
  h : ∀ a b, f (a * b) = f a * f b
  k : ∀ a, f (star a) = star (f a)
  y : A
  z : A
/-- Nonunital star map construction. -/
noncomputable abbrev JQStarWithoutUnitInput : Type 1 :=
  JQStarWithoutUnitData
noncomputable abbrev JQStarWithoutUnitLaw0 (x : JQStarWithoutUnitInput) : Prop := letI := x.r; letI := x.a; letI := x.u; letI := x.s; NonUnitalStarAlgHom.mk (NonUnitalAlgHom.mk x.f x.h) x.k (star (x.y * x.z)) = star (x.f x.y * x.f x.z)
end
section
open CategoryTheory
structure JQAdjointModuleEquivalenceData where
  R : Type
  [r : CommRing R]
  L : Type
  [l : LieRing L]
  [u : LieAlgebra R L]
  f : L →ₗ[R] L
  h : ∀ {y z : L}, f ⁅y,z⁆ = ⁅y,f z⁆
  g : L → L
  i : Function.LeftInverse g f
  j : Function.RightInverse g f
  y : L
  z : L
/-- Invertible Lie module map diagram. -/
noncomputable abbrev JQAdjointModuleEquivalenceInput : Type 1 :=
  JQAdjointModuleEquivalenceData
noncomputable abbrev JQAdjointModuleEquivalenceLaw0 (x : JQAdjointModuleEquivalenceInput) : Prop := letI := x.r; letI := x.l; letI := x.u; (LieModuleEquiv.mk (LieModuleHom.mk (L := x.L) x.f x.h) x.g x.i x.j).symm ⁅x.y,x.f x.z⁆ = ⁅x.y,x.z⁆
end
section
open CategoryTheory
structure JQLieInverseData where
  R : Type
  [r : CommRing R]
  L : Type
  [l : LieRing L]
  [u : LieAlgebra R L]
  f : L →ₗ⁅R⁆ L
  g : L → L
  i : Function.LeftInverse g f
  j : Function.RightInverse g f
  y : L
  z : L
/-- Invertible Lie algebra map diagram. -/
noncomputable abbrev JQLieInverseInput : Type 1 :=
  JQLieInverseData
noncomputable abbrev JQLieInverseLaw0 (x : JQLieInverseInput) : Prop := letI := x.r; letI := x.l; letI := x.u; (LieEquiv.mk x.f x.g x.i x.j).symm ⁅x.f x.y,x.f x.z⁆ = ⁅x.y,x.z⁆
end
section
open CategoryTheory
structure JQLieLeibnizData where
  R : Type
  [r : CommRing R]
  L : Type
  [l : LieRing L]
  [u : LieAlgebra R L]
  f : L →ₗ[R] L
  h : ∀ a b, f ⁅a,b⁆ = ⁅a,f b⁆ - ⁅b,f a⁆
  y : L
  z : L
/-- Lie Leibniz diagram. -/
noncomputable abbrev JQLieLeibnizInput : Type 1 :=
  JQLieLeibnizData
noncomputable abbrev JQLieLeibnizLaw0 (x : JQLieLeibnizInput) : Prop := letI := x.r; letI := x.l; letI := x.u; LieDerivation.mk x.f x.h ⁅x.y,x.z⁆ + ⁅x.z,x.f x.y⁆ = ⁅x.y,x.f x.z⁆
end
section
open CategoryTheory
structure JQSquareDerivativeData where
  R : Type
  A : Type
  [r : CommRing R]
  [a : CommRing A]
  [u : Algebra R A]
  d : A →ₗ[R] A
  h : d 1 = 0
  k : ∀ a b, d (a * b) = a • d b + b • d a
  y : A
/-- Leibniz square diagram. -/
noncomputable abbrev JQSquareDerivativeInput : Type 1 :=
  JQSquareDerivativeData
noncomputable abbrev JQSquareDerivativeLaw0 (x : JQSquareDerivativeInput) : Prop := letI := x.r; letI := x.a; letI := x.u; Derivation.mk x.d x.h x.k (x.y ^ 2) = 2 * x.y * x.d x.y
end
section
open CategoryTheory
structure JQCongruenceAssemblyData where
  R : Type
  [r : Ring R]
  S : Setoid R
  m : ∀ {a b c d}, S a b → S c d → S (a * c) (b * d)
  h : ∀ {a b c d}, S a b → S c d → S (a + c) (b + d)
  y : R
  z : R
  k : S y z
  c : R
/-- Ring congruence compatibility diagram. -/
noncomputable abbrev JQCongruenceAssemblyInput : Type 1 :=
  JQCongruenceAssemblyData
noncomputable abbrev JQCongruenceAssemblyLaw0 (x : JQCongruenceAssemblyInput) : Prop := letI := x.r; RingCon.mk (Con.mk x.S x.m) x.h (x.c * x.y + x.y) (x.c * x.z + x.z)
noncomputable abbrev JQCongruenceAssemblyLaw1 (x : JQCongruenceAssemblyInput) : Prop := letI := x.r; (ModuleCon.mk (S := x.R) (AddCon.mk x.S x.h) (fun c {_ _} h => x.m (x.S.refl c) h)).toAddCon.toSetoid (x.c • x.y) (x.c • x.z)
end
section
open CategoryTheory
structure JQBilinearIsometryData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  B : LinearMap.BilinForm R M
  C : LinearMap.BilinForm R M
  e : M ≃ₗ[R] M
  h : ∀ y z, C (e y) (e z) = B y z
  y : M
/-- Bilinear isometry diagram. -/
noncomputable abbrev JQBilinearIsometryInput : Type 1 :=
  JQBilinearIsometryData
noncomputable abbrev JQBilinearIsometryLaw0 (x : JQBilinearIsometryInput) : Prop := letI := x.r; letI := x.m; letI := x.u; (LinearMap.BilinForm.IsometryEquiv.mk (B₁ := x.B) (B₂ := x.C) x.e x.h).symm (LinearMap.BilinForm.Isometry.mk (B₁ := x.B) (B₂ := x.C) x.e.toLinearMap x.h x.y) = x.y
end
section
open CategoryTheory
structure JQQuadraticIsometryData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  B : QuadraticMap R M R
  C : QuadraticMap R M R
  e : M ≃ₗ[R] M
  h : ∀ y, C (e y) = B y
  y : M
/-- Quadratic isometry diagram. -/
noncomputable abbrev JQQuadraticIsometryInput : Type 1 :=
  JQQuadraticIsometryData
noncomputable abbrev JQQuadraticIsometryLaw0 (x : JQQuadraticIsometryInput) : Prop := letI := x.r; letI := x.m; letI := x.u; (QuadraticMap.IsometryEquiv.mk (Q₁ := x.B) (Q₂ := x.C) x.e x.h).symm (QuadraticMap.Isometry.mk (Q₁ := x.B) (Q₂ := x.C) x.e.toLinearMap x.h x.y) = x.y
end
section
open CategoryTheory
structure JQBialgebraAssemblyData where
  R : Type
  [r : CommRing R]
  A : Type
  [a : Ring A]
  [u : Algebra R A]
  [c : CoalgebraStruct R A]
  f : A →ₗ[R] A
  h : CoalgebraStruct.counit (R := R) ∘ₗ f = CoalgebraStruct.counit
  k : TensorProduct.map f f ∘ₗ CoalgebraStruct.comul = CoalgebraStruct.comul ∘ₗ f
  i : f 1 = 1
  m : ∀ a b, f (a * b) = f a * f b
  g : A → A
  j : Function.LeftInverse g f
  l : Function.RightInverse g f
  y : A
  z : A
/-- Invertible bialgebra map diagram. -/
noncomputable abbrev JQBialgebraAssemblyInput : Type 1 :=
  JQBialgebraAssemblyData
noncomputable abbrev JQBialgebraAssemblyLaw0 (x : JQBialgebraAssemblyInput) : Prop := letI := x.r; letI := x.a; letI := x.u; letI := x.c; BialgHom.mk (CoalgHom.mk x.f x.h x.k) x.i x.m (x.y * x.z) = x.f x.y * x.f x.z
noncomputable abbrev JQBialgebraAssemblyLaw1 (x : JQBialgebraAssemblyInput) : Prop := letI := x.r; letI := x.a; letI := x.u; letI := x.c; (BialgEquiv.mk (CoalgEquiv.mk (CoalgHom.mk x.f x.h x.k) x.g x.j x.l) x.m).symm (x.f x.y * x.f x.z) = x.y * x.z
end
section
open CategoryTheory
structure JQQuadraticAssemblyData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  q : M → R
  b : LinearMap.BilinForm R M
  h : ∀ a : R, ∀ y, q (a • y) = (a * a) • q y
  k : ∀ y z, q (y + z) = q y + q z + b y z
  y : M
/-- Quadratic companion diagram. -/
noncomputable abbrev JQQuadraticAssemblyInput : Type 1 :=
  JQQuadraticAssemblyData
noncomputable abbrev JQQuadraticAssemblyLaw0 (x : JQQuadraticAssemblyInput) : Prop := letI := x.r; letI := x.m; letI := x.u; QuadraticMap.mk (R := x.R) x.q x.h ⟨x.b,x.k⟩ (x.y + x.y) = (2 * 2 : x.R) • x.q x.y
end
section
open CategoryTheory
structure JQAlternatingAssemblyData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  I : Type
  f : (I → M) → R
  h : ∀ [DecidableEq I] (v : I → M) (i : I) (y z : M), f (Function.update v i (y + z)) = f (Function.update v i y) + f (Function.update v i z)
  k : ∀ [DecidableEq I] (v : I → M) (i : I) (a : R) (y : M), f (Function.update v i (a • y)) = a • f (Function.update v i y)
  j : ∀ v : I → M, ∀ i l, v i = v l → i ≠ l → f v = 0
  i : I
  l : I
  d : i ≠ l
  y : M
/-- Alternating multilinear data diagram. -/
noncomputable abbrev JQAlternatingAssemblyInput : Type 1 :=
  JQAlternatingAssemblyData
noncomputable abbrev JQAlternatingAssemblyLaw0 (x : JQAlternatingAssemblyInput) : Prop := letI := x.r; letI := x.m; letI := x.u; AlternatingMap.mk (MultilinearMap.mk (R := x.R) (M₁ := fun _ : x.I => x.M) x.f x.h x.k) x.j (fun _ => x.y) = 0
end
section
open CategoryTheory
structure JQCommutativeDistributionMonoidData where
  A : Type
  [u : AddCommMonoid A]
  [m : Mul A]
  l : ∀ a b c : A, a * (b + c) = a * b + a * c
  r : ∀ a b c : A, (a + b) * c = a * c + b * c
  z : ∀ a : A, 0 * a = 0
  t : ∀ a : A, a * 0 = 0
  c : ∀ a b : A, a * b = b * a
  y : A
  w : A
  v : A
/-- Commutative distributive additive monoid diagram. -/
noncomputable abbrev JQCommutativeDistributionMonoidInput : Type 1 :=
  JQCommutativeDistributionMonoidData
noncomputable abbrev JQCommutativeDistributionMonoidLaw0 (x : JQCommutativeDistributionMonoidInput) : Prop := letI := x.u; letI := x.m; letI : NonUnitalNonAssocSemiring x.A := NonUnitalNonAssocSemiring.mk x.l x.r x.z x.t; letI structureOf : NonUnitalNonAssocCommSemiring x.A := NonUnitalNonAssocCommSemiring.mk x.c; @Mul.mul x.A structureOf.toMul (x.y + x.w) x.v = x.v * x.y + x.v * x.w
end
section
open CategoryTheory
structure JQCommutativeDistributionGroupData where
  A : Type
  [u : AddCommGroup A]
  [m : Mul A]
  l : ∀ a b c : A, a * (b + c) = a * b + a * c
  r : ∀ a b c : A, (a + b) * c = a * c + b * c
  z : ∀ a : A, 0 * a = 0
  t : ∀ a : A, a * 0 = 0
  c : ∀ a b : A, a * b = b * a
  y : A
  w : A
  v : A
/-- Commutative distributive additive group diagram. -/
noncomputable abbrev JQCommutativeDistributionGroupInput : Type 1 :=
  JQCommutativeDistributionGroupData
noncomputable abbrev JQCommutativeDistributionGroupLaw0 (x : JQCommutativeDistributionGroupInput) : Prop := letI := x.u; letI := x.m; letI : NonUnitalNonAssocRing x.A := NonUnitalNonAssocRing.mk x.l x.r x.z x.t; letI structureOf : NonUnitalNonAssocCommRing x.A := NonUnitalNonAssocCommRing.mk x.c; @Mul.mul x.A structureOf.toMul (x.y + x.w) x.v = x.v * x.y + x.v * x.w
end
section
open CategoryTheory
structure JQCommutativeAssociationMonoidData where
  A : Type
  [u : NonUnitalNonAssocSemiring A]
  h : ∀ a b c : A, a * b * c = a * (b * c)
  c : ∀ a b : A, a * b = b * a
  y : A
  w : A
  v : A
/-- Associative commutative nonunital semiring diagram. -/
noncomputable abbrev JQCommutativeAssociationMonoidInput : Type 1 :=
  JQCommutativeAssociationMonoidData
noncomputable abbrev JQCommutativeAssociationMonoidLaw0 (x : JQCommutativeAssociationMonoidInput) : Prop := letI := x.u; letI : NonUnitalSemiring x.A := NonUnitalSemiring.mk x.h; letI structureOf : NonUnitalCommSemiring x.A := NonUnitalCommSemiring.mk x.c; @Mul.mul x.A structureOf.toMul x.y (x.w * x.v) = x.v * (x.w * x.y)
end
section
open CategoryTheory
structure JQCommutativeAssociationGroupData where
  A : Type
  [u : NonUnitalNonAssocRing A]
  h : ∀ a b c : A, a * b * c = a * (b * c)
  c : ∀ a b : A, a * b = b * a
  y : A
  w : A
  v : A
/-- Associative commutative nonunital ring diagram. -/
noncomputable abbrev JQCommutativeAssociationGroupInput : Type 1 :=
  JQCommutativeAssociationGroupData
noncomputable abbrev JQCommutativeAssociationGroupLaw0 (x : JQCommutativeAssociationGroupInput) : Prop := letI := x.u; letI : NonUnitalRing x.A := NonUnitalRing.mk x.h; letI structureOf : NonUnitalCommRing x.A := NonUnitalCommRing.mk x.c; @Mul.mul x.A structureOf.toMul x.y (x.w * x.v) = x.v * (x.w * x.y)
end
section
open CategoryTheory
structure JQStarConstructionData where
  A : Type
  [a : Ring A]
  f : A → A
  i : Function.Involutive f
  h : ∀ y z, f (y + z) = f y + f z
  m : ∀ y z, f (y * z) = f z * f y
  y : A
  z : A
/-- Involutive antiautomorphism diagram. -/
noncomputable abbrev JQStarConstructionInput : Type 1 :=
  JQStarConstructionData
noncomputable abbrev JQStarConstructionLaw0 (x : JQStarConstructionInput) : Prop := letI := x.a; letI : Star x.A := Star.mk x.f; letI : InvolutiveStar x.A := InvolutiveStar.mk x.i; letI structureOf : StarAddMonoid x.A := StarAddMonoid.mk x.h; @Star.star x.A structureOf.toStar (Star.star x.y + x.z) = x.y + Star.star x.z
noncomputable abbrev JQStarConstructionLaw1 (x : JQStarConstructionInput) : Prop := letI := x.a; letI : Star x.A := Star.mk x.f; letI : InvolutiveStar x.A := InvolutiveStar.mk x.i; letI : StarMul x.A := StarMul.mk x.m; letI structureOf : StarRing x.A := StarRing.mk x.h; @Star.star x.A structureOf.toStar ((x.y + x.z) * x.y) = Star.star x.y * (Star.star x.y + Star.star x.z)
end
section
open CategoryTheory
structure JQCommutativeGroupsData where
  A : Type
  [a : DivInvMonoid A]
  i : ∀ y : A, y⁻¹ * y = 1
  c : ∀ y z : A, y * z = z * y
  y : A
  z : A
/-- Commutative inverse law diagram. -/
noncomputable abbrev JQCommutativeGroupsInput : Type 1 :=
  JQCommutativeGroupsData
noncomputable abbrev JQCommutativeGroupsLaw0 (x : JQCommutativeGroupsInput) : Prop := letI := x.a; letI : Group x.A := Group.mk x.i; letI : CommGroup x.A := CommGroup.mk x.c; x.y * x.z * x.y⁻¹ = x.z
end
section
open CategoryTheory
structure JQCommutativeAdditiveGroupsData where
  A : Type
  [a : SubNegMonoid A]
  i : ∀ y : A, -y + y = 0
  c : ∀ y z : A, y + z = z + y
  y : A
  z : A
/-- Commutative negative law diagram. -/
noncomputable abbrev JQCommutativeAdditiveGroupsInput : Type 1 :=
  JQCommutativeAdditiveGroupsData
noncomputable abbrev JQCommutativeAdditiveGroupsLaw0 (x : JQCommutativeAdditiveGroupsInput) : Prop := letI := x.a; letI : AddGroup x.A := AddGroup.mk x.i; letI : AddCommGroup x.A := AddCommGroup.mk x.c; x.y + x.z + -x.y = x.z
end
section
open CategoryTheory
structure JQAbsorbingMultiplicationData where
  A : Type
  [m : Mul A]
  [o : One A]
  [z : Zero A]
  h : ∀ a : A, 1 * a = a
  k : ∀ a : A, a * 1 = a
  i : ∀ a : A, 0 * a = 0
  j : ∀ a : A, a * 0 = 0
  y : A
  w : A
/-- Unital absorbing multiplication diagram. -/
noncomputable abbrev JQAbsorbingMultiplicationInput : Type 1 :=
  JQAbsorbingMultiplicationData
noncomputable abbrev JQAbsorbingMultiplicationLaw0 (x : JQAbsorbingMultiplicationInput) : Prop := letI := x.m; letI := x.o; letI := x.z; letI structureOf : MulZeroClass x.A := MulZeroClass.mk x.i x.j; @Mul.mul x.A structureOf.toMul (x.y * 0) x.w = 0
noncomputable abbrev JQAbsorbingMultiplicationLaw1 (x : JQAbsorbingMultiplicationInput) : Prop := letI := x.m; letI := x.o; letI := x.z; letI : MulOneClass x.A := MulOneClass.mk x.h x.k; letI structureOf : MulZeroOneClass x.A := MulZeroOneClass.mk x.i x.j; @Mul.mul x.A structureOf.toMul (1 * x.y) (0 * 1) = 0
end
section
open CategoryTheory
structure JQMonoidAbsorptionData where
  A : Type
  [m : Monoid A]
  [z : Zero A]
  h : ∀ a : A, 0 * a = 0
  k : ∀ a : A, a * 0 = 0
  y : A
  n : ℕ
/-- Monoid absorption diagram. -/
noncomputable abbrev JQMonoidAbsorptionInput : Type 1 :=
  JQMonoidAbsorptionData
noncomputable abbrev JQMonoidAbsorptionLaw0 (x : JQMonoidAbsorptionInput) : Prop := letI := x.m; letI := x.z; letI : MonoidWithZero x.A := MonoidWithZero.mk x.h x.k; (x.y * 0) ^ (x.n + 1) = 0
end
section
open CategoryTheory
structure JQAdditiveRearrangementData where
  A : Type
  [a : Add A]
  h : ∀ y z w : A, y + z + w = y + (z + w)
  c : ∀ y z : A, y + z = z + y
  y : A
  z : A
  w : A
/-- Commutative addition diagram. -/
noncomputable abbrev JQAdditiveRearrangementInput : Type 1 :=
  JQAdditiveRearrangementData
noncomputable abbrev JQAdditiveRearrangementLaw0 (x : JQAdditiveRearrangementInput) : Prop := letI := x.a; letI : AddSemigroup x.A := AddSemigroup.mk x.h; letI structureOf : AddCommSemigroup x.A := AddCommSemigroup.mk x.c; @Add.add x.A structureOf.toAdd x.y (x.z + x.w) = x.z + (x.y + x.w)
end
section
open CategoryTheory
structure JQDistributiveExpansionData where
  A : Type
  [a : Add A]
  [m : Mul A]
  h : ∀ y z w : A, y * (z + w) = y * z + y * w
  k : ∀ y z w : A, (y + z) * w = y * w + z * w
  y : A
  z : A
  w : A
  v : A
/-- Distributive multiplication diagram. -/
noncomputable abbrev JQDistributiveExpansionInput : Type 1 :=
  JQDistributiveExpansionData
noncomputable abbrev JQDistributiveExpansionLaw0 (x : JQDistributiveExpansionInput) : Prop := letI := x.a; letI := x.m; letI structureOf : Distrib x.A := Distrib.mk x.h x.k; @Mul.mul x.A structureOf.toMul (x.y + x.z) (x.w + x.v) = (x.y * x.w + x.y * x.v) + (x.z * x.w + x.z * x.v)
end
section
open CategoryTheory
structure JQActionWithAbsorptionData where
  M : Type
  [m : MonoidWithZero M]
  A : Type
  [z : Zero A]
  [u : SMul M A]
  h : ∀ a b : M, ∀ y : A, (a * b) • y = a • b • y
  k : ∀ y : A, (1 : M) • y = y
  i : ∀ a : M, a • (0 : A) = 0
  j : ∀ y : A, (0 : M) • y = 0
  c : M
  y : A
/-- Absorbing monoid action diagram. -/
noncomputable abbrev JQActionWithAbsorptionInput : Type 1 :=
  JQActionWithAbsorptionData
noncomputable abbrev JQActionWithAbsorptionLaw0 (x : JQActionWithAbsorptionInput) : Prop := letI := x.m; letI := x.z; letI := x.u; letI : SemigroupAction x.M x.A := SemigroupAction.mk x.h; letI : MulAction x.M x.A := MulAction.mk x.k; letI structureOf : MulActionWithZero x.M x.A := MulActionWithZero.mk x.i x.j; @SMul.smul _ x.A structureOf.toSMul (x.c * 0) x.y = 0
noncomputable abbrev JQActionWithAbsorptionLaw1 (x : JQActionWithAbsorptionInput) : Prop := letI := x.m; letI := x.z; letI := x.u; letI : SMulZeroClass x.M x.A := SMulZeroClass.mk x.i; letI structureOf : SMulWithZero x.M x.A := SMulWithZero.mk x.j; @SMul.smul _ x.A structureOf.toSMul x.c ((0 : x.M) • x.y) = 0
end
section
open CategoryTheory
structure JQActionDistributionData where
  M : Type
  A : Type
  [a : AddMonoid A]
  [u : SMul M A]
  i : ∀ c : M, c • (0 : A) = 0
  k : ∀ c : M, ∀ y z : A, c • (y + z) = c • y + c • z
  c : M
  y : A
  z : A
/-- Scalar distribution diagram. -/
noncomputable abbrev JQActionDistributionInput : Type 1 :=
  JQActionDistributionData
noncomputable abbrev JQActionDistributionLaw0 (x : JQActionDistributionInput) : Prop := letI := x.a; letI := x.u; letI : SMulZeroClass x.M x.A := SMulZeroClass.mk x.i; letI structureOf : DistribSMul x.M x.A := DistribSMul.mk x.k; @SMul.smul _ x.A structureOf.toSMul x.c ((x.y + x.z) + 0) = x.c • x.y + x.c • x.z
end
section
open CategoryTheory
structure JQSemiringActionsData where
  M : Type
  A : Type
  [m : Monoid M]
  [a : Semiring A]
  [u : DistribMulAction M A]
  i : ∀ c : M, c • (1 : A) = 1
  k : ∀ c : M, ∀ y z : A, c • (y * z) = c • y * c • z
  c : M
  y : A
  z : A
/-- Semiring action extension diagram. -/
noncomputable abbrev JQSemiringActionsInput : Type 1 :=
  JQSemiringActionsData
noncomputable abbrev JQSemiringActionsLaw0 (x : JQSemiringActionsInput) : Prop := letI := x.m; letI := x.a; letI := x.u; letI structureOf : MulDistribMulAction x.M x.A := MulDistribMulAction.mk x.i x.k; @SMul.smul _ x.A structureOf.toSMul x.c (x.y * 1) = x.c • x.y
noncomputable abbrev JQSemiringActionsLaw1 (x : JQSemiringActionsInput) : Prop := letI := x.m; letI := x.a; letI := x.u; letI structureOf : MulSemiringAction x.M x.A := MulSemiringAction.mk x.i x.k; @SMul.smul _ x.A structureOf.toSMul x.c (x.y * (x.z + x.y)) = x.c • x.y * (x.c • x.z + x.c • x.y)
end
section
open CategoryTheory
structure JQTranslationAssemblyData where
  G : Type
  H : Type
  [g : AddGroup G]
  [h : AddGroup H]
  a : G
  b : H
  e : G ≃ H
  k : ∀ t, e (t + a) = e t + b
  y : G
/-- Translation intertwining diagram. -/
noncomputable abbrev JQTranslationAssemblyInput : Type 1 :=
  JQTranslationAssemblyData
noncomputable abbrev JQTranslationAssemblyLaw0 (x : JQTranslationAssemblyInput) : Prop := letI := x.g; letI := x.h; (AddConstEquiv.mk (a := x.a) (b := x.b) x.e x.k).symm (AddConstMap.mk (a := x.a) (b := x.b) x.e x.k x.y + x.b) = x.y + x.a
end
section
open CategoryTheory
structure JQCharacterAssemblyData where
  A : Type
  B : Type
  [a : AddMonoid A]
  [b : Monoid B]
  f : A → B
  z : f 0 = 1
  k : ∀ y w, f (y + w) = f y * f w
  y : A
/-- Additive character construction. -/
noncomputable abbrev JQCharacterAssemblyInput : Type 1 :=
  JQCharacterAssemblyData
noncomputable abbrev JQCharacterAssemblyLaw0 (x : JQCharacterAssemblyInput) : Prop := letI := x.a; letI := x.b; AddChar.mk x.f x.z x.k (x.y + x.y) = x.f x.y ^ 2
end
/-- a homomorphism of commutative monoids to a monoid with zero vanishing on nonunits -/
abbrev JBCharacterFromMonoid : Type _ := Σ A B : Type, Σ _a : CommMonoid A, Σ _b : CommMonoidWithZero B, {f : A →* B // ∀ x, ¬IsUnit x → f x = 0}
noncomputable abbrev JBCharacterFromMonoidProperty (x : JBCharacterFromMonoid) : Prop := by
  rcases x with ⟨A,B,h,i,f,p⟩
  exact letI := h; letI := i; ∀ x, MulChar.mk f p x = f x
/-- a primitive additive character taking values in a cyclotomic extension -/
abbrev JBPrimitiveCharacterBundle : Type _ := Σ R K : Type, Σ _r : CommRing R, Σ _k : Field K, Σ n : PNat, {f : AddChar R (CyclotomicField (n : ℕ) K) // f.IsPrimitive}
noncomputable abbrev JBPrimitiveCharacterBundleProperty (x : JBPrimitiveCharacterBundle) : Prop := by
  rcases x with ⟨R,K,h,i,n,f,p⟩
  exact letI := h; letI := i; ∀ x, (AddChar.PrimitiveAddChar.mk n f p).char x = f x
/-- an additive monoid with an acting monoid and a type of weights -/
abbrev JBTrivialSlashAction : Type _ := Σ A G _K : Type, AddMonoid A × Monoid G
noncomputable abbrev JBTrivialSlashActionProperty (x : JBTrivialSlashAction) : Prop := by
  rcases x with ⟨A,G,K,h,i⟩
  exact letI := h; letI := i; ∀ k : K, ∀ g : G, ∀ x : A, (SlashAction.mk (fun (_ : K) (_ : G) (a : A) => a) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)).map k g x = x
/-- a slash invariant function for a subgroup and integral weight -/
abbrev JBModularAssembly : Type _ := Σ Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ), Σ k : ℤ, SlashInvariantForm Γ k
noncomputable abbrev JBModularAssemblyProperty (x : JBModularAssembly) : Prop := by
  rcases x with ⟨Γ,k,f⟩
  exact open scoped Manifold in ∀ (h : MDiff (f : UpperHalfPlane → ℂ)) (b : ∀ {c : OnePoint ℝ}, IsCusp c Γ → c.IsBoundedAt f.toFun k) (z : UpperHalfPlane), ModularForm.mk f h b z = f z
/-- a slash invariant function for a subgroup and integral weight -/
abbrev JBCuspidalAssembly : Type _ := Σ Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ), Σ k : ℤ, SlashInvariantForm Γ k
noncomputable abbrev JBCuspidalAssemblyProperty (x : JBCuspidalAssembly) : Prop := by
  rcases x with ⟨Γ,k,f⟩
  exact open scoped Manifold in ∀ (h : MDiff (f : UpperHalfPlane → ℂ)) (b : ∀ {c : OnePoint ℝ}, IsCusp c Γ → c.IsZeroAt f.toFun k) (z : UpperHalfPlane), CuspForm.mk f h b z = f z
/-- a function on the upper half plane invariant under a subgroup at a fixed integral weight -/
abbrev JBInvariantFunctionAssembly : Type _ := Σ Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ), Σ k : ℤ, {f : UpperHalfPlane → ℂ // ∀ γ ∈ Γ, SlashAction.map k γ f = f}
noncomputable abbrev JBInvariantFunctionAssemblyProperty (x : JBInvariantFunctionAssembly) : Prop := by
  rcases x with ⟨Γ,k,f,h⟩
  exact ∀ z : UpperHalfPlane, SlashInvariantForm.mk (Γ := Γ) (k := k) f h z = f z
/-- a bounding sieve and a real level at least one -/
abbrev JBSieveLevelExtension : Type _ := BoundingSieve × {D : ℝ // 1 ≤ D}
noncomputable abbrev JBSieveLevelExtensionProperty (x : JBSieveLevelExtension) : Prop := by
  rcases x with ⟨s,D,h⟩
  exact (SelbergSieve.mk s D h).toBoundingSieve = s ∧ (SelbergSieve.mk s D h).level = D
section
open CategoryTheory
structure JQAbsoluteValueConstructionData where
  A : Type
  B : Type
  [a : Semiring A]
  [b : Semiring B]
  [o : PartialOrder B]
  f : A →ₙ* B
  h : ∀ y, 0 ≤ f y
  k : ∀ y, f y = 0 ↔ y = 0
  t : ∀ y z, f (y + z) ≤ f y + f z
  y : A
  z : A
/-- Absolute value construction diagram. -/
noncomputable abbrev JQAbsoluteValueConstructionInput : Type 1 :=
  JQAbsoluteValueConstructionData
noncomputable abbrev JQAbsoluteValueConstructionLaw0 (x : JQAbsoluteValueConstructionInput) : Prop := letI := x.a; letI := x.b; letI := x.o; AbsoluteValue.mk x.f x.h x.k x.t (x.y * x.z + x.y * x.z) ≤ x.f x.y * x.f x.z + x.f x.y * x.f x.z
end
section
open CategoryTheory
structure JQValuationConstructionData where
  A : Type
  B : Type
  [a : Ring A]
  [b : LinearOrderedCommMonoidWithZero B]
  f : A →*₀ B
  t : ∀ y z, f (y + z) ≤ max (f y) (f z)
  y : A
  z : A
/-- Ultrametric valuation diagram. -/
noncomputable abbrev JQValuationConstructionInput : Type 1 :=
  JQValuationConstructionData
noncomputable abbrev JQValuationConstructionLaw0 (x : JQValuationConstructionInput) : Prop := letI := x.a; letI := x.b; Valuation.mk x.f x.t (x.y * x.z + x.y * x.z) ≤ x.f x.y * x.f x.z
end
section
open CategoryTheory
structure JQPositiveConeAssemblyData where
  R : Type
  [r : CommRing R]
  S : Subsemiring R
  p : ∀ {y : R}, y ∈ S → -y ∈ S → y = 0
  h : ∀ {y : R}, IsSquare y → y ∈ S
  k : -1 ∉ S
  y : R
/-- Pointed ring preordering diagram. -/
noncomputable abbrev JQPositiveConeAssemblyInput : Type 1 :=
  JQPositiveConeAssemblyData
noncomputable abbrev JQPositiveConeAssemblyLaw0 (x : JQPositiveConeAssemblyInput) : Prop := letI := x.r; x.y * x.y ∈ RingPreordering.mk x.S x.h x.k
noncomputable abbrev JQPositiveConeAssemblyLaw1 (x : JQPositiveConeAssemblyInput) : Prop := letI := x.r; x.y ∈ RingCone.mk x.S x.p → -x.y ∈ AddGroupCone.mk x.S.toAddSubmonoid x.p → x.y = 0
end
section
open CategoryTheory
structure JQPointedMonoidData where
  G : Type
  [g : CommGroup G]
  S : Submonoid G
  p : ∀ {y : G}, y ∈ S → y⁻¹ ∈ S → y = 1
  y : G
  z : G
/-- Pointed submonoid diagram. -/
noncomputable abbrev JQPointedMonoidInput : Type 1 :=
  JQPointedMonoidData
noncomputable abbrev JQPointedMonoidLaw0 (x : JQPointedMonoidInput) : Prop := letI := x.g; x.y / x.z ∈ GroupCone.mk x.S x.p → x.z / x.y ∈ x.S → x.y = x.z
end
section
open CategoryTheory
structure JQPrimeSpectrumConversionData where
  R : Type
  [r : CommRing R]
  I : Ideal R
  h : I.IsMaximal
  k : I ≠ ⊥
  y : R
  z : R
/-- Nonzero maximal ideal diagram. -/
noncomputable abbrev JQPrimeSpectrumConversionInput : Type 1 :=
  JQPrimeSpectrumConversionData
noncomputable abbrev JQPrimeSpectrumConversionLaw0 (x : JQPrimeSpectrumConversionInput) : Prop := letI := x.r; x.y * x.z ∈ (MaximalSpectrum.mk x.I x.h).asIdeal → x.y ∈ (IsDedekindDomain.HeightOneSpectrum.mk x.I x.h.isPrime x.k).asIdeal ∨ x.z ∈ x.I
end
section
open CategoryTheory
structure JQAbelianForgetfulData where
  G : Type
  [g : CommGroup G]
  [h : Finite G]
/-- Multiplicative forgetful functor diagram. -/
noncomputable abbrev JQAbelianForgetfulInput : Type 1 :=
  JQAbelianForgetfulData
noncomputable abbrev JQAbelianForgetfulLaw0 (x : JQAbelianForgetfulInput) : Prop := letI := x.g; letI := x.h; (forget₂ GrpCat MonCat).obj ((forget₂ CommGrpCat GrpCat).obj (CommGrpCat.mk x.G)) = (forget₂ CommMonCat MonCat).obj (CommMonCat.mk x.G)
noncomputable abbrev JQAbelianForgetfulLaw1 (x : JQAbelianForgetfulInput) : Prop := letI := x.g; letI := x.h; (forget₂ GrpCat MonCat).obj (FiniteGrp.mk (GrpCat.mk x.G)).toGrp = MonCat.mk x.G
end
section
open CategoryTheory
structure JQAddAbelianForgetfulData where
  G : Type
  [g : AddCommGroup G]
  [h : Finite G]
/-- Additive forgetful functor diagram. -/
noncomputable abbrev JQAddAbelianForgetfulInput : Type 1 :=
  JQAddAbelianForgetfulData
noncomputable abbrev JQAddAbelianForgetfulLaw0 (x : JQAddAbelianForgetfulInput) : Prop := letI := x.g; letI := x.h; (forget₂ AddGrpCat AddMonCat).obj ((forget₂ AddCommGrpCat AddGrpCat).obj (AddCommGrpCat.mk x.G)) = (forget₂ AddCommMonCat AddMonCat).obj (AddCommMonCat.mk x.G)
noncomputable abbrev JQAddAbelianForgetfulLaw1 (x : JQAddAbelianForgetfulInput) : Prop := letI := x.g; letI := x.h; (forget₂ AddGrpCat AddMonCat).obj (FiniteAddGrp.mk (AddGrpCat.mk x.G)).toAddGrp = AddMonCat.mk x.G
end
section
open CategoryTheory
structure JQSemigroupForgettingData where
  G : Type
  [g : Semigroup G]
  A : Type
  [a : AddSemigroup A]
/-- Semigroup forgetful diagram. -/
noncomputable abbrev JQSemigroupForgettingInput : Type 1 :=
  JQSemigroupForgettingData
noncomputable abbrev JQSemigroupForgettingLaw0 (x : JQSemigroupForgettingInput) : Prop := letI := x.g; letI := x.a; (forget₂ Semigrp MagmaCat).obj (Semigrp.mk x.G) = MagmaCat.mk x.G
noncomputable abbrev JQSemigroupForgettingLaw1 (x : JQSemigroupForgettingInput) : Prop := letI := x.g; letI := x.a; (forget₂ AddSemigrp AddMagmaCat).obj (AddSemigrp.mk x.A) = AddMagmaCat.mk x.A
end
section
open CategoryTheory
structure JQBialgebraForgettingData where
  R : Type
  [r : CommRing R]
  A : Type
  [a : Ring A]
  [b : Bialgebra R A]
  f : BialgHom R A A
  y : A
/-- Bialgebra forgetful diagram. -/
noncomputable abbrev JQBialgebraForgettingInput : Type 1 :=
  JQBialgebraForgettingData
noncomputable abbrev JQBialgebraForgettingLaw0 (x : JQBialgebraForgettingInput) : Prop := letI := x.r; letI := x.a; letI := x.b; (forget₂ (BialgCat x.R) (CoalgCat x.R)).obj (BialgCat.mk (R := x.R) x.A) = CoalgCat.mk (ModuleCat.of x.R x.A) (inferInstanceAs (Coalgebra x.R x.A))
noncomputable abbrev JQBialgebraForgettingLaw1 (x : JQBialgebraForgettingInput) : Prop := letI := x.r; letI := x.a; letI := x.b; ((forget₂ (BialgCat x.R) (CoalgCat x.R)).map (BialgCat.Hom.mk (V := BialgCat.mk (R := x.R) x.A) (W := BialgCat.mk (R := x.R) x.A) x.f)) x.y = (CoalgCat.Hom.mk (V := CoalgCat.of x.R x.A) (W := CoalgCat.of x.R x.A) x.f.toCoalgHom).toCoalgHom' x.y
end
section
open CategoryTheory
structure JQSemimoduleCompositionData where
  R : Type
  [r : Semiring R]
  M : SemimoduleCat R
  N : SemimoduleCat R
  P : SemimoduleCat R
  f : M →ₗ[R] N
  g : N →ₗ[R] P
  y : M
/-- Semimodule morphism composition diagram. -/
noncomputable abbrev JQSemimoduleCompositionInput : Type 1 :=
  JQSemimoduleCompositionData
noncomputable abbrev JQSemimoduleCompositionLaw0 (x : JQSemimoduleCompositionInput) : Prop := letI := x.r; (CategoryStruct.comp (X := x.M) (Y := x.N) (Z := x.P) (SemimoduleCat.Hom.mk (M := x.M) (N := x.N) x.f : x.M ⟶ x.N) (SemimoduleCat.Hom.mk (M := x.N) (N := x.P) x.g : x.N ⟶ x.P)) x.y = x.g (x.f x.y)
end
section
open CategoryTheory
structure JQWordConcatenationData where
  A : Type
  y : A
  z : A
  s : List A
  t : List A
/-- Nonempty word concatenation diagram. -/
noncomputable abbrev JQWordConcatenationInput : Type 1 :=
  JQWordConcatenationData
noncomputable abbrev JQWordConcatenationLaw0 (x : JQWordConcatenationInput) : Prop := FreeSemigroup.mk x.y x.s * FreeSemigroup.mk x.z x.t = FreeSemigroup.mk x.y (x.s ++ (x.z :: x.t))
noncomputable abbrev JQWordConcatenationLaw1 (x : JQWordConcatenationInput) : Prop := FreeAddSemigroup.mk x.y x.s + FreeAddSemigroup.mk x.z x.t = FreeAddSemigroup.mk x.y (x.s ++ (x.z :: x.t))
end
section
open CategoryTheory
structure JQNormalFiniteIndexData where
  G : Type
  [g : Group G]
  S : Subgroup G
  h : S.Normal
  k : S.FiniteIndex
  y : S
  z : G
/-- Finite index normal subgroup diagram. -/
noncomputable abbrev JQNormalFiniteIndexInput : Type 1 :=
  JQNormalFiniteIndexData
noncomputable abbrev JQNormalFiniteIndexLaw0 (x : JQNormalFiniteIndexInput) : Prop := letI := x.g; x.z * x.y.val * x.z⁻¹ ∈ FiniteIndexNormalSubgroup.mk x.S x.h x.k
end
section
open CategoryTheory
structure JQNormalFiniteIndexAddData where
  G : Type
  [g : AddGroup G]
  S : AddSubgroup G
  h : S.Normal
  k : S.FiniteIndex
  y : S
  z : G
/-- Finite index normal additive subgroup diagram. -/
noncomputable abbrev JQNormalFiniteIndexAddInput : Type 1 :=
  JQNormalFiniteIndexAddData
noncomputable abbrev JQNormalFiniteIndexAddLaw0 (x : JQNormalFiniteIndexAddInput) : Prop := letI := x.g; x.z + x.y.val + -x.z ∈ FiniteIndexNormalAddSubgroup.mk x.S x.h x.k
end
section
open CategoryTheory
structure JQSplitSequenceData where
  N : Type
  E : Type
  G : Type
  [n : Group N]
  [a : Group E]
  [g : Group G]
  i : N →* E
  p : E →* G
  h : Function.Injective i
  l : i.range = p.ker
  t : Function.Surjective p
  s : G →* E
  u : Function.RightInverse s p
  y : G
  z : G
/-- Multiplicative split extension diagram. -/
noncomputable abbrev JQSplitSequenceInput : Type 1 :=
  JQSplitSequenceData
noncomputable abbrev JQSplitSequenceLaw0 (x : JQSplitSequenceInput) : Prop := letI := x.n; letI := x.a; letI := x.g; GroupExtension.Splitting.mk (S := GroupExtension.mk x.i x.p x.h x.l x.t) x.s x.u (x.y * x.z) = GroupExtension.Section.mk (S := GroupExtension.mk x.i x.p x.h x.l x.t) x.s x.u x.y * GroupExtension.Section.mk (S := GroupExtension.mk x.i x.p x.h x.l x.t) x.s x.u x.z
noncomputable abbrev JQSplitSequenceLaw1 (x : JQSplitSequenceInput) : Prop := letI := x.n; letI := x.a; letI := x.g; (GroupExtension.mk x.i x.p x.h x.l x.t).rightHom (GroupExtension.Section.mk (S := GroupExtension.mk x.i x.p x.h x.l x.t) x.s x.u x.y) = x.y
end
section
open CategoryTheory
structure JQAddSplitSequenceData where
  N : Type
  E : Type
  G : Type
  [n : AddGroup N]
  [a : AddGroup E]
  [g : AddGroup G]
  i : N →+ E
  p : E →+ G
  h : Function.Injective i
  l : i.range = p.ker
  t : Function.Surjective p
  s : G →+ E
  u : Function.RightInverse s p
  y : G
  z : G
/-- Additive split extension diagram. -/
noncomputable abbrev JQAddSplitSequenceInput : Type 1 :=
  JQAddSplitSequenceData
noncomputable abbrev JQAddSplitSequenceLaw0 (x : JQAddSplitSequenceInput) : Prop := letI := x.n; letI := x.a; letI := x.g; AddGroupExtension.Splitting.mk (S := AddGroupExtension.mk x.i x.p x.h x.l x.t) x.s x.u (x.y + x.z) = AddGroupExtension.Section.mk (S := AddGroupExtension.mk x.i x.p x.h x.l x.t) x.s x.u x.y + AddGroupExtension.Section.mk (S := AddGroupExtension.mk x.i x.p x.h x.l x.t) x.s x.u x.z
noncomputable abbrev JQAddSplitSequenceLaw1 (x : JQAddSplitSequenceInput) : Prop := letI := x.n; letI := x.a; letI := x.g; (AddGroupExtension.mk x.i x.p x.h x.l x.t).rightHom (AddGroupExtension.Section.mk (S := AddGroupExtension.mk x.i x.p x.h x.l x.t) x.s x.u x.y) = x.y
end
section
open CategoryTheory
structure JQExtensionEquivalenceData where
  N : Type
  E : Type
  F : Type
  G : Type
  [n : Group N]
  [a : Group E]
  [b : Group F]
  [g : Group G]
  S : GroupExtension N E G
  T : GroupExtension N F G
  e : E ≃* F
  h : ⇑e ∘ ⇑S.inl = ⇑T.inl
  l : ⇑T.rightHom ∘ ⇑e = ⇑S.rightHom
  y : N
/-- Multiplicative extension equivalence diagram. -/
noncomputable abbrev JQExtensionEquivalenceInput : Type 1 :=
  JQExtensionEquivalenceData
noncomputable abbrev JQExtensionEquivalenceLaw0 (x : JQExtensionEquivalenceInput) : Prop := letI := x.n; letI := x.a; letI := x.b; letI := x.g; x.T.rightHom (GroupExtension.Equiv.mk (S := x.S) (S' := x.T) x.e x.h x.l (x.S.inl x.y)) = x.S.rightHom (x.S.inl x.y)
end
section
open CategoryTheory
structure JQAddExtensionEquivalenceData where
  N : Type
  E : Type
  F : Type
  G : Type
  [n : AddGroup N]
  [a : AddGroup E]
  [b : AddGroup F]
  [g : AddGroup G]
  S : AddGroupExtension N E G
  T : AddGroupExtension N F G
  e : E ≃+ F
  h : ⇑e ∘ ⇑S.inl = ⇑T.inl
  l : ⇑T.rightHom ∘ ⇑e = ⇑S.rightHom
  y : N
/-- Additive extension equivalence diagram. -/
noncomputable abbrev JQAddExtensionEquivalenceInput : Type 1 :=
  JQAddExtensionEquivalenceData
noncomputable abbrev JQAddExtensionEquivalenceLaw0 (x : JQAddExtensionEquivalenceInput) : Prop := letI := x.n; letI := x.a; letI := x.b; letI := x.g; x.T.rightHom (AddGroupExtension.Equiv.mk (S := x.S) (S' := x.T) x.e x.h x.l (x.S.inl x.y)) = x.S.rightHom (x.S.inl x.y)
end
section
open CategoryTheory
structure JQLieBracketAssemblyData where
  R : Type
  A : Type
  [r : CommRing R]
  [a : AddCommGroup A]
  [m : Module R A]
  [b : Bracket A A]
  h : ∀ y z w : A, ⁅y + z,w⁆ = ⁅y,w⁆ + ⁅z,w⁆
  k : ∀ y z w : A, ⁅y,z + w⁆ = ⁅y,z⁆ + ⁅y,w⁆
  s : ∀ y : A, ⁅y,y⁆ = 0
  j : ∀ y z w : A, ⁅y,⁅z,w⁆⁆ = ⁅⁅y,z⁆,w⁆ + ⁅z,⁅y,w⁆⁆
  t : ∀ c : R, ∀ y z : A, ⁅y,c • z⁆ = c • ⁅y,z⁆
  c : R
  y : A
  z : A
/-- Bilinear Lie bracket diagram. -/
noncomputable abbrev JQLieBracketAssemblyInput : Type 1 :=
  JQLieBracketAssemblyData
noncomputable abbrev JQLieBracketAssemblyLaw0 (x : JQLieBracketAssemblyInput) : Prop := letI := x.r; letI := x.a; letI := x.m; letI := x.b; letI lieOf : LieRing x.A := LieRing.mk x.h x.k x.s x.j; letI structureOf : LieAlgebra x.R x.A := LieAlgebra.mk x.t; @Bracket.bracket x.A x.A lieOf.toBracket (@SMul.smul _ x.A structureOf.toSMul x.c x.y) x.z = x.c • ⁅x.y,x.z⁆
end
section
open CategoryTheory
structure JQLieModuleAssemblyData where
  L : Type
  A : Type
  [l : LieRing L]
  [a : AddCommGroup A]
  [b : Bracket L A]
  h : ∀ y z : L, ∀ w : A, ⁅y + z,w⁆ = ⁅y,w⁆ + ⁅z,w⁆
  k : ∀ y : L, ∀ z w : A, ⁅y,z + w⁆ = ⁅y,z⁆ + ⁅y,w⁆
  j : ∀ y z : L, ∀ w : A, ⁅y,⁅z,w⁆⁆ = ⁅⁅y,z⁆,w⁆ + ⁅z,⁅y,w⁆⁆
  y : L
  z : L
  w : A
/-- Lie module identity diagram. -/
noncomputable abbrev JQLieModuleAssemblyInput : Type 1 :=
  JQLieModuleAssemblyData
noncomputable abbrev JQLieModuleAssemblyLaw0 (x : JQLieModuleAssemblyInput) : Prop := letI := x.l; letI := x.a; letI := x.b; letI structureOf : LieRingModule x.L x.A := LieRingModule.mk x.h x.k x.j; @Bracket.bracket x.L x.A structureOf.toBracket ⁅x.y,x.z⁆ x.w = ⁅x.y,⁅x.z,x.w⁆⁆ - ⁅x.z,⁅x.y,x.w⁆⁆
end
section
open CategoryTheory
structure JQMonicRootAssemblyData where
  R : Type
  [r : CommRing R]
  A : Type
  [a : CommRing A]
  [u : Algebra R A]
  f : Polynomial R
  p : Polynomial R →ₐ[R] A
  h : Function.Surjective p
  k : RingHom.ker p = Ideal.span {f}
  m : f.Monic
/-- Monic polynomial quotient diagram. -/
noncomputable abbrev JQMonicRootAssemblyInput : Type 1 :=
  JQMonicRootAssemblyData
noncomputable abbrev JQMonicRootAssemblyLaw0 (x : JQMonicRootAssemblyInput) : Prop := letI := x.r; letI := x.a; letI := x.u; (IsAdjoinRootMonic.mk (IsAdjoinRoot.mk (f := x.f) x.p x.h x.k) x.m).map x.f = 0
end
section
open CategoryTheory
structure JQPowerBasisAssemblyData where
  R : Type
  [r : CommRing R]
  A : Type
  [a : Ring A]
  [u : Algebra R A]
  y : A
  n : ℕ
  b : Module.Basis (Fin n) R A
  h : ∀ i, b i = y ^ (i : ℕ)
  i : Fin n
/-- Power basis construction diagram. -/
noncomputable abbrev JQPowerBasisAssemblyInput : Type 1 :=
  JQPowerBasisAssemblyData
noncomputable abbrev JQPowerBasisAssemblyLaw0 (x : JQPowerBasisAssemblyInput) : Prop := letI := x.r; letI := x.a; letI := x.u; (PowerBasis.mk x.y x.n x.b x.h).basis.repr (x.y ^ (x.i : ℕ)) x.i = 1
end
section
open CategoryTheory
structure JQQuandleAssemblyData where
  A : Type
  f : A → A → A
  g : A → A → A
  h : ∀ {y z w}, f y (f z w) = f (f y z) (f y w)
  i : ∀ y, Function.LeftInverse (g y) (f y)
  k : ∀ y, Function.RightInverse (g y) (f y)
  l : ∀ {y}, f y y = y
  y : A
/-- Invertible idempotent shelf diagram. -/
noncomputable abbrev JQQuandleAssemblyInput : Type 1 :=
  JQQuandleAssemblyData
noncomputable abbrev JQQuandleAssemblyLaw0 (x : JQQuandleAssemblyInput) : Prop := letI : Shelf x.A := Shelf.mk x.f x.h; letI : Rack x.A := Rack.mk x.g x.i x.k; letI structureOf : Quandle x.A := Quandle.mk x.l; @Rack.invAct x.A structureOf.toRack x.y x.y = x.y
end
section
open CategoryTheory
structure JQUnitalShelfAssemblyData where
  A : Type
  [u : One A]
  f : A → A → A
  h : ∀ {y z w}, f y (f z w) = f (f y z) (f y w)
  i : ∀ y, f 1 y = y
  k : ∀ y, f y 1 = y
  y : A
/-- Unital shelf diagram. -/
noncomputable abbrev JQUnitalShelfAssemblyInput : Type 1 :=
  JQUnitalShelfAssemblyData
noncomputable abbrev JQUnitalShelfAssemblyLaw0 (x : JQUnitalShelfAssemblyInput) : Prop := letI := x.u; letI : Shelf x.A := Shelf.mk x.f x.h; letI structureOf : UnitalShelf x.A := UnitalShelf.mk x.i x.k; @Shelf.act x.A structureOf.toShelf x.y x.y = x.y
end
section
open CategoryTheory
structure JQElementaryRowOperationData where
  R : Type
  [r : CommRing R]
  I : Type
  [f : Fintype I]
  [d : DecidableEq I]
  i : I
  j : I
  h : i ≠ j
  c : R
/-- Elementary row addition diagram. -/
noncomputable abbrev JQElementaryRowOperationInput : Type 1 :=
  JQElementaryRowOperationData
noncomputable abbrev JQElementaryRowOperationLaw0 (x : JQElementaryRowOperationInput) : Prop := letI := x.r; letI := x.f; letI := x.d; (Matrix.TransvectionStruct.mk x.i x.j x.h x.c).toMatrix.det = 1
end
section
open CategoryTheory
structure JQAffineSpanAssemblyData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  I : Type
  f : I → M
  h : AffineIndependent R f
  k : affineSpan R (Set.range f) = ⊤
  S : Set M
  l : ∀ c : R, ∀ {y z w : M}, y ∈ S → z ∈ S → w ∈ S → c • (y - z) + w ∈ S
  t : ∀ i, f i ∈ S
  y : M
/-- Affine spanning set diagram. -/
noncomputable abbrev JQAffineSpanAssemblyInput : Type 1 :=
  JQAffineSpanAssemblyData
noncomputable abbrev JQAffineSpanAssemblyLaw0 (x : JQAffineSpanAssemblyInput) : Prop := letI := x.r; letI := x.m; letI := x.u; x.y ∈ AffineSubspace.mk (k := x.R) x.S x.l
noncomputable abbrev JQAffineSpanAssemblyLaw1 (x : JQAffineSpanAssemblyInput) : Prop := letI := x.r; letI := x.m; letI := x.u; x.y ∈ affineSpan x.R (Set.range ⇑(AffineBasis.mk x.f x.h x.k))
end
section
open CategoryTheory
structure JQGradedAssemblyData where
  R : Type
  [r : CommRing R]
  A : Type
  [a : Ring A]
  [u : Algebra R A]
  S : ℕ → Submodule R A
  [s : GradedAlgebra S]
  f : A →ₐ[R] A
  h : ∀ {i} {y : A}, y ∈ S i → f y ∈ S i
  i : ℕ
  y : S i
/-- Grading preserving algebra map diagram. -/
noncomputable abbrev JQGradedAssemblyInput : Type 1 :=
  JQGradedAssemblyData
noncomputable abbrev JQGradedAssemblyLaw0 (x : JQGradedAssemblyInput) : Prop := letI := x.r; letI := x.a; letI := x.u; letI := x.s; GradedAlgHom.mk (𝒜 := x.S) (ℬ := x.S) x.f x.h x.y.val ∈ x.S x.i
noncomputable abbrev JQGradedAssemblyLaw1 (x : JQGradedAssemblyInput) : Prop := letI := x.r; letI := x.a; letI := x.u; letI := x.s; GradedRingHom.mk (𝒜 := x.S) (ℬ := x.S) x.f.toRingHom x.h x.y.val = GradedAlgHom.mk (𝒜 := x.S) (ℬ := x.S) x.f x.h x.y.val
end
section
open CategoryTheory
structure JQCentroidAssemblyData where
  A : Type
  [a : NonUnitalNonAssocSemiring A]
  f : A →+ A
  h : ∀ y z, f (y * z) = y * f z
  k : ∀ y z, f (y * z) = f y * z
  y : A
  z : A
/-- Centroid multiplier diagram. -/
noncomputable abbrev JQCentroidAssemblyInput : Type 1 :=
  JQCentroidAssemblyData
noncomputable abbrev JQCentroidAssemblyLaw0 (x : JQCentroidAssemblyInput) : Prop := letI := x.a; CentroidHom.mk x.f x.h x.k x.y * x.z = x.y * CentroidHom.mk x.f x.h x.k x.z
end
section
open CategoryTheory
structure JQPositiveAssemblyData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  [p : PartialOrder M]
  f : M →ₗ[R] M
  h : Monotone f
  y : M
  k : 0 ≤ y
/-- Monotone linear map diagram. -/
noncomputable abbrev JQPositiveAssemblyInput : Type 1 :=
  JQPositiveAssemblyData
noncomputable abbrev JQPositiveAssemblyLaw0 (x : JQPositiveAssemblyInput) : Prop := letI := x.r; letI := x.m; letI := x.u; letI := x.p; 0 ≤ PositiveLinearMap.mk x.f x.h x.y
end
section
open CategoryTheory
structure JQPolynomialSequenceAssemblyData where
  R : Type
  [r : CommRing R]
  f : ℕ → Polynomial R
  h : ∀ i, (f i).degree = ↑i
  n : ℕ
/-- Degree indexed polynomial diagram. -/
noncomputable abbrev JQPolynomialSequenceAssemblyInput : Type 1 :=
  JQPolynomialSequenceAssemblyData
noncomputable abbrev JQPolynomialSequenceAssemblyLaw0 (x : JQPolynomialSequenceAssemblyInput) : Prop := letI := x.r; Polynomial.Sequence.mk x.f x.h x.n ≠ 0
end
section
open CategoryTheory
structure JQCoxeterAssemblyData where
  I : Type
  M : Matrix I I ℕ
  h : M.IsSymm
  k : ∀ i, M i i = 1
  l : ∀ i j, i ≠ j → M i j ≠ 1
  W : Type
  [w : Group W]
  e : W ≃* (CoxeterMatrix.mk M h k l).Group
  i : I
/-- Coxeter matrix realization diagram. -/
noncomputable abbrev JQCoxeterAssemblyInput : Type 1 :=
  JQCoxeterAssemblyData
noncomputable abbrev JQCoxeterAssemblyLaw0 (x : JQCoxeterAssemblyInput) : Prop := letI := x.w; (CoxeterSystem.mk (M := CoxeterMatrix.mk x.M x.h x.k x.l) x.e).simple x.i ^ 2 = 1
end
section
open CategoryTheory
structure JQFiniteModulePresentationData where
  R : Type
  [r : Ring R]
  n : ℕ
  S : Submodule R (Fin n → R)
  y : Fin n → R
/-- Finite free module quotient diagram. -/
noncomputable abbrev JQFiniteModulePresentationInput : Type 1 :=
  JQFiniteModulePresentationData
noncomputable abbrev JQFiniteModulePresentationLaw0 (x : JQFiniteModulePresentationInput) : Prop := letI := x.r; (Submodule.Quotient.mk x.y : (FGModuleRepr.mk x.n x.S).repr) = 0 ↔ x.y ∈ x.S
end
section
open CategoryTheory
structure JQHopfCompositionData where
  R : Type
  [r : CommRing R]
  A : HopfAlgCat R
  B : HopfAlgCat R
  C : HopfAlgCat R
  f : BialgHom R A B
  g : BialgHom R B C
  y : A
/-- Hopf algebra composition diagram. -/
noncomputable abbrev JQHopfCompositionInput : Type 1 :=
  JQHopfCompositionData
noncomputable abbrev JQHopfCompositionLaw0 (x : JQHopfCompositionInput) : Prop := letI := x.r; (CategoryStruct.comp (X := x.A) (Y := x.B) (Z := x.C) (HopfAlgCat.Hom.mk (V := x.A) (W := x.B) x.f : x.A ⟶ x.B) (HopfAlgCat.Hom.mk (V := x.B) (W := x.C) x.g : x.B ⟶ x.C)) x.y = x.g (x.f x.y)
end
section
open CategoryTheory
structure JQCommHopfCompositionData where
  R : Type
  [r : CommRing R]
  A : CommHopfAlgCat R
  B : CommHopfAlgCat R
  C : CommHopfAlgCat R
  f : BialgHom R A B
  g : BialgHom R B C
  y : A
/-- Commutative Hopf algebra composition diagram. -/
noncomputable abbrev JQCommHopfCompositionInput : Type 1 :=
  JQCommHopfCompositionData
noncomputable abbrev JQCommHopfCompositionLaw0 (x : JQCommHopfCompositionInput) : Prop := letI := x.r; (CategoryStruct.comp (X := x.A) (Y := x.B) (Z := x.C) (CommHopfAlgCat.Hom.mk (A := x.A) (B := x.B) x.f : x.A ⟶ x.B) (CommHopfAlgCat.Hom.mk (A := x.B) (B := x.C) x.g : x.B ⟶ x.C)) x.y = x.g (x.f x.y)
end
section
open CategoryTheory
structure JQFiniteAlgebraPresentationData where
  R : Type
  [r : CommRing R]
  n : ℕ
  I : Ideal (MvPolynomial (Fin n) R)
  p : MvPolynomial (Fin n) R
/-- Finite type algebra quotient diagram. -/
noncomputable abbrev JQFiniteAlgebraPresentationInput : Type 1 :=
  JQFiniteAlgebraPresentationData
noncomputable abbrev JQFiniteAlgebraPresentationLaw0 (x : JQFiniteAlgebraPresentationInput) : Prop := letI := x.r; Ideal.Quotient.mk (FGAlgCatSkeleton.mk x.n x.I).I x.p = 0 ↔ x.p ∈ x.I
end
section
open CategoryTheory
structure JQGroupPresentationData where
  G : Type
  [g : Group G]
  I : Type
  s : Group.Generators G I
  S : Set (FreeGroup I)
  h : s.lift.ker = Subgroup.normalClosure S
  y : S
/-- Group generators and relations diagram. -/
noncomputable abbrev JQGroupPresentationInput : Type 1 :=
  JQGroupPresentationData
noncomputable abbrev JQGroupPresentationLaw0 (x : JQGroupPresentationInput) : Prop := letI := x.g; (Group.Presentation.mk x.s x.S x.h).lift x.y.val = 1
end
section
open CategoryTheory
structure JQModulePresentationData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  I : Type
  J : Type
  f : J → I →₀ R
  s : (Module.Relations.mk I J f).Solution M
  h : s.IsPresentation
  j : J
/-- Module presentation diagram. -/
noncomputable abbrev JQModulePresentationInput : Type 1 :=
  JQModulePresentationData
noncomputable abbrev JQModulePresentationLaw0 (x : JQModulePresentationInput) : Prop := letI := x.r; letI := x.m; letI := x.u; (Module.Presentation.mk (Module.Relations.mk x.I x.J x.f) x.s x.h).toSolution.π (x.f x.j) = 0
end
section
open CategoryTheory
structure JQModuleActionConstructionData where
  R : Type
  A : Type
  [r : Semiring R]
  [a : AddCommMonoid A]
  [m : MulAction R A]
  h : ∀ c : R, c • (0 : A) = 0
  k : ∀ c : R, ∀ y z : A, c • (y + z) = c • y + c • z
  l : ∀ c d : R, ∀ y : A, (c + d) • y = c • y + d • y
  i : ∀ y : A, (0 : R) • y = 0
  c : R
  d : R
  y : A
  z : A
/-- Distributive module action diagram. -/
noncomputable abbrev JQModuleActionConstructionInput : Type 1 :=
  JQModuleActionConstructionData
noncomputable abbrev JQModuleActionConstructionLaw0 (x : JQModuleActionConstructionInput) : Prop := letI := x.r; letI := x.a; letI := x.m; letI : DistribMulAction x.R x.A := DistribMulAction.mk x.h x.k; letI structureOf : Module x.R x.A := Module.mk x.l x.i; @SMul.smul _ x.A structureOf.toSMul (x.c + x.d) (x.y + x.z) = (x.c • x.y + x.c • x.z) + (x.d • x.y + x.d • x.z)
end
section
open CategoryTheory
structure JQAlgebraActionConstructionData where
  R : Type
  A : Type
  [r : CommSemiring R]
  [a : Semiring A]
  [m : SMul R A]
  f : R →+* A
  h : ∀ c y, f c * y = y * f c
  k : ∀ c : R, ∀ y : A, c • y = f c * y
  c : R
  y : A
  z : A
/-- Central scalar map diagram. -/
noncomputable abbrev JQAlgebraActionConstructionInput : Type 1 :=
  JQAlgebraActionConstructionData
noncomputable abbrev JQAlgebraActionConstructionLaw0 (x : JQAlgebraActionConstructionInput) : Prop := letI := x.r; letI := x.a; letI := x.m; letI structureOf : Algebra x.R x.A := Algebra.mk x.f x.h x.k; (@SMul.smul _ x.A structureOf.toSMul x.c x.y) * x.z = x.y * (x.c • x.z)
end
section
open CategoryTheory
structure JQPowerConstructionData where
  A : Type
  [a : Mul A]
  [u : One A]
  p : ℕ → A → A
  h : ∀ y z w : A, y * z * w = y * (z * w)
  i : ∀ y : A, 1 * y = y
  k : ∀ y : A, y * 1 = y
  l : ∀ y, p 0 y = 1
  t : ∀ n y, p (n + 1) y = p n y * y
  c : ∀ y z : A, y * z = z * y
  y : A
  z : A
  n : ℕ
/-- Commutative monoid power diagram. -/
noncomputable abbrev JQPowerConstructionInput : Type 1 :=
  JQPowerConstructionData
noncomputable abbrev JQPowerConstructionLaw0 (x : JQPowerConstructionInput) : Prop := letI := x.a; letI := x.u; letI : NPow x.A := NPow.mk x.p; letI : Monoid x.A := Monoid.mk x.h x.i x.k x.l x.t; letI structureOf : CommMonoid x.A := CommMonoid.mk x.c; (@Mul.mul x.A structureOf.toMul x.y x.z) ^ x.n = x.y ^ x.n * x.z ^ x.n
end
section
open CategoryTheory
structure JQMultipleConstructionData where
  A : Type
  [a : Add A]
  [u : Zero A]
  p : ℕ → A → A
  h : ∀ y z w : A, y + z + w = y + (z + w)
  i : ∀ y : A, 0 + y = y
  k : ∀ y : A, y + 0 = y
  l : ∀ y, p 0 y = 0
  t : ∀ n y, p (n + 1) y = p n y + y
  c : ∀ y z : A, y + z = z + y
  y : A
  z : A
  n : ℕ
/-- Commutative monoid multiple diagram. -/
noncomputable abbrev JQMultipleConstructionInput : Type 1 :=
  JQMultipleConstructionData
noncomputable abbrev JQMultipleConstructionLaw0 (x : JQMultipleConstructionInput) : Prop := letI := x.a; letI := x.u; letI : NSMul x.A := NSMul.mk x.p; letI : AddMonoid x.A := AddMonoid.mk x.h x.i x.k x.l x.t; letI structureOf : AddCommMonoid x.A := AddCommMonoid.mk x.c; x.n • (@Add.add x.A structureOf.toAdd x.y x.z) = x.n • x.y + x.n • x.z
end
section
open CategoryTheory
structure JQCommutativeProductConstructionData where
  A : Type
  [m : Mul A]
  h : ∀ y z w : A, y * z * w = y * (z * w)
  c : ∀ y z : A, y * z = z * y
  y : A
  z : A
  w : A
/-- Commutative product diagram. -/
noncomputable abbrev JQCommutativeProductConstructionInput : Type 1 :=
  JQCommutativeProductConstructionData
noncomputable abbrev JQCommutativeProductConstructionLaw0 (x : JQCommutativeProductConstructionInput) : Prop := letI := x.m; letI : Semigroup x.A := Semigroup.mk x.h; letI structureOf : CommSemigroup x.A := CommSemigroup.mk x.c; @Mul.mul x.A structureOf.toMul x.y (x.z * x.w) = x.z * (x.y * x.w)
noncomputable abbrev JQCommutativeProductConstructionLaw1 (x : JQCommutativeProductConstructionInput) : Prop := letI := x.m; letI structureOf : CommMagma x.A := CommMagma.mk x.c; @Mul.mul x.A structureOf.toMul (x.y * x.z) x.w = x.w * (x.z * x.y)
end
section
open CategoryTheory
structure JQCommutativeSumConstructionData where
  A : Type
  [m : Add A]
  [z : Zero A]
  h : ∀ y : A, 0 + y = y
  k : ∀ y : A, y + 0 = y
  c : ∀ y z : A, y + z = z + y
  y : A
  w : A
/-- Commutative additive identity diagram. -/
noncomputable abbrev JQCommutativeSumConstructionInput : Type 1 :=
  JQCommutativeSumConstructionData
noncomputable abbrev JQCommutativeSumConstructionLaw0 (x : JQCommutativeSumConstructionInput) : Prop := letI := x.m; letI := x.z; letI zeroOf : AddZeroClass x.A := AddZeroClass.mk x.h x.k; letI structureOf : AddCommMagma x.A := AddCommMagma.mk x.c; @Add.add x.A structureOf.toAdd (@Add.add x.A zeroOf.toAdd 0 x.y) (x.w + 0) = x.w + x.y
end
section
open CategoryTheory
structure JQAdditiveTorsorConstructionData where
  G : Type
  A : Type
  [g : AddGroup G]
  [n : Nonempty A]
  f : G → A → A
  d : A → A → G
  h : ∀ u v : G, ∀ p : A, f (u + v) p = f u (f v p)
  k : ∀ p, f 0 p = p
  i : ∀ p q, f (d p q) q = p
  j : ∀ u p, d (f u p) p = u
  p : A
  q : A
  r : A
/-- Additive displacement diagram. -/
noncomputable abbrev JQAdditiveTorsorConstructionInput : Type 1 :=
  JQAdditiveTorsorConstructionData
noncomputable abbrev JQAdditiveTorsorConstructionLaw0 (x : JQAdditiveTorsorConstructionInput) : Prop := letI := x.g; letI := x.n; letI : VAdd x.G x.A := VAdd.mk x.f; letI : AddSemigroupAction x.G x.A := AddSemigroupAction.mk x.h; letI : AddAction x.G x.A := AddAction.mk x.k; letI : VSub x.G x.A := VSub.mk x.d; letI structureOf : AddTorsor x.G x.A := AddTorsor.mk x.i x.j; (@VSub.vsub x.G x.A structureOf.toVSub x.p x.q) + (x.q -ᵥ x.r) = x.p -ᵥ x.r
end
section
open CategoryTheory
structure JQMultiplicativeTorsorConstructionData where
  G : Type
  A : Type
  [g : Group G]
  [m : MulAction G A]
  [n : Nonempty A]
  d : A → A → G
  i : ∀ p q, d p q • q = p
  j : ∀ u : G, ∀ p, d (u • p) p = u
  p : A
  q : A
  r : A
/-- Multiplicative displacement diagram. -/
noncomputable abbrev JQMultiplicativeTorsorConstructionInput : Type 1 :=
  JQMultiplicativeTorsorConstructionData
noncomputable abbrev JQMultiplicativeTorsorConstructionLaw0 (x : JQMultiplicativeTorsorConstructionInput) : Prop := letI := x.g; letI := x.m; letI := x.n; letI : SDiv x.G x.A := SDiv.mk x.d; letI structureOf : Torsor x.G x.A := Torsor.mk x.i x.j; (@SDiv.sdiv x.G x.A structureOf.toSDiv x.p x.q) * (x.q /ₛ x.r) = x.p /ₛ x.r
end
section
open CategoryTheory
structure JQSemiringConstructionData where
  A : Type
  [a : AddCommMonoid A]
  [m : Monoid A]
  [n : NatCast A]
  h : ∀ y : A, 0 * y = 0
  k : ∀ y : A, y * 0 = 0
  i : ∀ y z w : A, y * (z + w) = y * z + y * w
  j : ∀ y z w : A, (y + z) * w = y * w + z * w
  t : ((0 : ℕ) : A) = 0
  l : ∀ n : ℕ, ((n + 1 : ℕ) : A) = (n : A) + 1
  c : ∀ y z : A, y * z = z * y
  y : A
  z : A
/-- Commutative semiring extension diagram. -/
noncomputable abbrev JQSemiringConstructionInput : Type 1 :=
  JQSemiringConstructionData
noncomputable abbrev JQSemiringConstructionLaw0 (x : JQSemiringConstructionInput) : Prop := letI := x.a; letI := x.m; letI := x.n; letI : Semiring x.A := Semiring.mk x.h x.k x.i x.j x.t x.l; letI structureOf : CommSemiring x.A := CommSemiring.mk x.c; (@Add.add x.A structureOf.toAdd x.y x.z) ^ 2 = x.y ^ 2 + 2 * x.y * x.z + x.z ^ 2
end
section
open CategoryTheory
structure JQBooleanConstructionData where
  A : Type
  [a : Ring A]
  h : ∀ y : A, IsIdempotentElem y
  y : A
  z : A
/-- Idempotent ring diagram. -/
noncomputable abbrev JQBooleanConstructionInput : Type 1 :=
  JQBooleanConstructionData
noncomputable abbrev JQBooleanConstructionLaw0 (x : JQBooleanConstructionInput) : Prop := letI := x.a; letI : BooleanRing x.A := BooleanRing.mk x.h; x.y * x.z = x.z * x.y
end
section
open CategoryTheory
structure JQAdditiveDistributionData where
  G : Type
  A : Type
  [g : AddMonoid G]
  [a : AddMonoid A]
  [m : AddAction G A]
  h : ∀ u : G, u +ᵥ (0 : A) = 0
  k : ∀ u : G, ∀ y z : A, u +ᵥ (y + z) = (u +ᵥ y) + (u +ᵥ z)
  u : G
  y : A
  z : A
/-- Additive action extension diagram. -/
noncomputable abbrev JQAdditiveDistributionInput : Type 1 :=
  JQAdditiveDistributionData
noncomputable abbrev JQAdditiveDistributionLaw0 (x : JQAdditiveDistributionInput) : Prop := letI := x.g; letI := x.a; letI := x.m; letI structureOf : AddDistribAddAction x.G x.A := AddDistribAddAction.mk x.h x.k; @VAdd.vadd x.G x.A structureOf.toVAdd x.u ((x.y + x.z) + 0) = (x.u +ᵥ x.y) + (x.u +ᵥ x.z)
end
section
open CategoryTheory
structure JQCommutativeZeroConstructionData where
  A : Type
  [a : CommMonoid A]
  [z : Zero A]
  h : ∀ y : A, 0 * y = 0
  k : ∀ y : A, y * 0 = 0
  y : A
  w : A
  n : ℕ
  t : y ^ n = 0
/-- Commutative absorbing product diagram. -/
noncomputable abbrev JQCommutativeZeroConstructionInput : Type 1 :=
  JQCommutativeZeroConstructionData
noncomputable abbrev JQCommutativeZeroConstructionLaw0 (x : JQCommutativeZeroConstructionInput) : Prop := letI := x.a; letI := x.z; letI : CommMonoidWithZero x.A := CommMonoidWithZero.mk x.h x.k; (x.y * x.w) ^ x.n = 0
end
section
open CategoryTheory
structure JQTwoSidedInverseData where
  A : Type
  [a : Monoid A]
  y : A
  z : A
  h : z * y = 1
  k : y * z = 1
  w : A
/-- Two sided multiplicative inverse diagram. -/
noncomputable abbrev JQTwoSidedInverseInput : Type 1 :=
  JQTwoSidedInverseData
noncomputable abbrev JQTwoSidedInverseLaw0 (x : JQTwoSidedInverseInput) : Prop := letI := x.a; letI : Invertible x.y := Invertible.mk x.z x.h x.k; ⅟x.y * (x.y * x.w) = x.w
end
section
open CategoryTheory
structure JQInvariantRepresentationData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  G : Type
  [g : Monoid G]
  ρ : Representation R G M
  S : Submodule R M
  h : ∀ t : G, ∀ {y : M}, y ∈ S → ρ t y ∈ S
  t : G
  w : G
  y : S
/-- Invariant representation submodule diagram. -/
noncomputable abbrev JQInvariantRepresentationInput : Type 1 :=
  JQInvariantRepresentationData
noncomputable abbrev JQInvariantRepresentationLaw0 (x : JQInvariantRepresentationInput) : Prop := letI := x.r; letI := x.m; letI := x.u; letI := x.g; x.ρ x.t (x.ρ x.w x.y.val) ∈ (Subrepresentation.mk (ρ := x.ρ) x.S x.h).toSubmodule
end
section
open CategoryTheory
structure JQPartialLinearConstructionData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  S : Submodule R M
  f : S →ₗ[R] M
  y : S
  z : S
/-- Partial linear map diagram. -/
noncomputable abbrev JQPartialLinearConstructionInput : Type 1 :=
  JQPartialLinearConstructionData
noncomputable abbrev JQPartialLinearConstructionLaw0 (x : JQPartialLinearConstructionInput) : Prop := letI := x.r; letI := x.m; letI := x.u; (LinearPMap.mk x.S x.f).toFun (x.y + x.z) = x.f x.y + x.f x.z
end
section
open CategoryTheory
structure JQShelfAssemblyMapData where
  A : Type
  B : Type
  [a : Shelf A]
  [b : Shelf B]
  f : A → B
  h : ∀ {y z}, f (Shelf.act y z) = Shelf.act (f y) (f z)
  y : A
  z : A
  w : A
/-- Shelf homomorphism diagram. -/
noncomputable abbrev JQShelfAssemblyMapInput : Type 1 :=
  JQShelfAssemblyMapData
noncomputable abbrev JQShelfAssemblyMapLaw0 (x : JQShelfAssemblyMapInput) : Prop := letI := x.a; letI := x.b; ShelfHom.mk x.f x.h (Shelf.act x.y (Shelf.act x.z x.w)) = Shelf.act (x.f x.y) (Shelf.act (x.f x.z) (x.f x.w))
end
section
open CategoryTheory
structure JQScalarRelationAssemblyData where
  G : Type
  M : Type
  [g : Group G]
  [m : MulAction G M]
  S : Setoid M
  h : ∀ t : G, ∀ {a b : M}, S a b → S (t • a) (t • b)
  t : G
  y : M
  z : M
/-- Scalar invariant equivalence diagram. -/
noncomputable abbrev JQScalarRelationAssemblyInput : Type 1 :=
  JQScalarRelationAssemblyData
noncomputable abbrev JQScalarRelationAssemblyLaw0 (x : JQScalarRelationAssemblyInput) : Prop := letI := x.g; letI := x.m; (SMulCon.mk (S := x.G) x.S x.h).toSetoid (x.t • x.y) (x.t • x.z) ↔ x.S x.y x.z
end
section
open CategoryTheory
structure JQTranslationRelationAssemblyData where
  G : Type
  M : Type
  [g : AddGroup G]
  [m : AddAction G M]
  S : Setoid M
  h : ∀ t : G, ∀ {a b : M}, S a b → S (t +ᵥ a) (t +ᵥ b)
  t : G
  y : M
  z : M
/-- Translation invariant equivalence diagram. -/
noncomputable abbrev JQTranslationRelationAssemblyInput : Type 1 :=
  JQTranslationRelationAssemblyData
noncomputable abbrev JQTranslationRelationAssemblyLaw0 (x : JQTranslationRelationAssemblyInput) : Prop := letI := x.g; letI := x.m; (VAddCon.mk (S := x.G) x.S x.h).toSetoid (x.t +ᵥ x.y) (x.t +ᵥ x.z) ↔ x.S x.y x.z
end
section
open CategoryTheory
structure JQTranslationStableSetData where
  G : Type
  M : Type
  [g : AddGroup G]
  [m : AddAction G M]
  S : Set M
  h : ∀ t : G, ∀ {a : M}, a ∈ S → t +ᵥ a ∈ S
  t : G
  y : M
/-- Translation stable set diagram. -/
noncomputable abbrev JQTranslationStableSetInput : Type 1 :=
  JQTranslationStableSetData
noncomputable abbrev JQTranslationStableSetLaw0 (x : JQTranslationStableSetInput) : Prop := letI := x.g; letI := x.m; x.t +ᵥ x.y ∈ SubAddAction.mk (R := x.G) x.S x.h ↔ x.y ∈ x.S
end
section
open CategoryTheory
structure JQSaturationAssemblyData where
  M : Type
  [m : Monoid M]
  S : Submonoid M
  h : S.MulSaturated
  y : M
  z : M
/-- Saturated submonoid diagram. -/
noncomputable abbrev JQSaturationAssemblyInput : Type 1 :=
  JQSaturationAssemblyData
noncomputable abbrev JQSaturationAssemblyLaw0 (x : JQSaturationAssemblyInput) : Prop := letI := x.m; x.y * x.z ∈ SaturatedSubmonoid.mk x.S x.h ↔ x.y ∈ x.S ∧ x.z ∈ x.S
end
section
open CategoryTheory
structure JQAddSaturationAssemblyData where
  M : Type
  [m : AddMonoid M]
  S : AddSubmonoid M
  h : S.AddSaturated
  y : M
  z : M
/-- Saturated additive submonoid diagram. -/
noncomputable abbrev JQAddSaturationAssemblyInput : Type 1 :=
  JQAddSaturationAssemblyData
noncomputable abbrev JQAddSaturationAssemblyLaw0 (x : JQAddSaturationAssemblyInput) : Prop := letI := x.m; x.y + x.z ∈ SaturatedAddSubmonoid.mk x.S x.h ↔ x.y ∈ x.S ∧ x.z ∈ x.S
end
section
open CategoryTheory
structure JQStarSemigroupAssemblyData where
  A : Type
  [a : Semigroup A]
  [s : Star A]
  S : Subsemigroup A
  h : ∀ {y : A}, y ∈ S → Star.star y ∈ S
  y : S
  z : S
/-- Star stable semigroup diagram. -/
noncomputable abbrev JQStarSemigroupAssemblyInput : Type 1 :=
  JQStarSemigroupAssemblyData
noncomputable abbrev JQStarSemigroupAssemblyLaw0 (x : JQStarSemigroupAssemblyInput) : Prop := letI := x.a; letI := x.s; Star.star (x.y.val * x.z.val) ∈ (SubStarSemigroup.mk x.S x.h).toSubsemigroup
end
section
open CategoryTheory
structure JQValuationRingAssemblyData where
  K : Type
  [k : Field K]
  S : Subring K
  h : ∀ t : K, t ≠ 0 → t ∈ S ∨ t⁻¹ ∈ S
  y : Kˣ
  z : Kˣ
/-- Valuation subring comparison diagram. -/
noncomputable abbrev JQValuationRingAssemblyInput : Type 1 :=
  JQValuationRingAssemblyData
noncomputable abbrev JQValuationRingAssemblyLaw0 (x : JQValuationRingAssemblyInput) : Prop := letI := x.k; x.y.val / x.z.val ∈ ValuationSubring.mk x.S (fun t => Classical.byCases (p := t = 0) (fun h => Or.inl (h.symm ▸ x.S.zero_mem)) (x.h t)) ∨ x.z.val / x.y.val ∈ x.S
end
section
open CategoryTheory
structure JQRingInvolutionAssemblyData where
  R : Type
  [r : Ring R]
  e : R ≃+* MulOpposite R
  h : ∀ y, MulOpposite.unop (e (MulOpposite.unop (e y))) = y
  y : R
  z : R
/-- Involutive opposite ring diagram. -/
noncomputable abbrev JQRingInvolutionAssemblyInput : Type 1 :=
  JQRingInvolutionAssemblyData
noncomputable abbrev JQRingInvolutionAssemblyLaw0 (x : JQRingInvolutionAssemblyInput) : Prop := letI := x.r; MulOpposite.unop ((RingInvo.mk x.e x.h).toRingEquiv (x.y * x.z)) = MulOpposite.unop (x.e x.z) * MulOpposite.unop (x.e x.y)
end
section
open CategoryTheory
structure JQProjectiveAssemblyData where
  K : Type
  M : Type
  [k : Field K]
  [m : AddCommGroup M]
  [u : Module K M]
  S : Set (Projectivization K M)
  h : ∀ y z : M, ∀ hy : y ≠ 0, ∀ hz : z ≠ 0, ∀ hw : y + z ≠ 0, Projectivization.mk K y hy ∈ S → Projectivization.mk K z hz ∈ S → Projectivization.mk K (y + z) hw ∈ S
  y : M
  z : M
  i : y ≠ 0
  j : z ≠ 0
  l : y + z ≠ 0
  a : Projectivization.mk K y i ∈ S
  b : Projectivization.mk K z j ∈ S
/-- Projective subspace closure diagram. -/
noncomputable abbrev JQProjectiveAssemblyInput : Type 1 :=
  JQProjectiveAssemblyData
noncomputable abbrev JQProjectiveAssemblyLaw0 (x : JQProjectiveAssemblyInput) : Prop := letI := x.k; letI := x.m; letI := x.u; Projectivization.mk x.K (x.y + x.z) x.l ∈ Projectivization.Subspace.mk x.S x.h
end
section LimitPresentationComparison
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3241QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : C
  P : ObjectProperty C
  A : LimitPresentation D X
  h : ∀ j, P (A.diag.obj j)
  B : Cone A.diag
  j : D
abbrev JFNewCat3241QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3241QData C
open Classical in
noncomputable abbrev JFNewCat3241QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3241QInputOf C) : (letI := S.d; S.B.pt ⟶ S.A.diag.obj S.j) := letI := S.d; let p := ObjectProperty.LimitOfShape.mk (P := S.P) (LimitPresentation.mk S.A.diag S.A.π S.A.isLimit) S.h; p.isLimit.lift S.B ≫ p.π.app S.j
open Classical in
noncomputable abbrev JFNewCat3241QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3241QInputOf C) : (letI := S.d; S.B.pt ⟶ S.A.diag.obj S.j) := letI := S.d; S.B.π.app S.j
end LimitPresentationComparison
section ColimitPresentationComparison
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3242QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : C
  P : ObjectProperty C
  A : ColimitPresentation D X
  h : ∀ j, P (A.diag.obj j)
  B : Cocone A.diag
  j : D
abbrev JFNewCat3242QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3242QData C
open Classical in
noncomputable abbrev JFNewCat3242QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3242QInputOf C) : (letI := S.d; S.A.diag.obj S.j ⟶ S.B.pt) := letI := S.d; let p := ObjectProperty.ColimitOfShape.mk (P := S.P) (ColimitPresentation.mk S.A.diag S.A.ι S.A.isColimit) S.h; p.ι.app S.j ≫ p.isColimit.desc S.B
open Classical in
noncomputable abbrev JFNewCat3242QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3242QInputOf C) : (letI := S.d; S.A.diag.obj S.j ⟶ S.B.pt) := letI := S.d; S.B.ι.app S.j
end ColimitPresentationComparison
section LiftedLimitComponent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3243QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  U : Type
  [u : Leanify.Types.SmallCategory U]
  F : D ⥤ C
  G : C ⥤ U
  A : Cone (F ⋙ G)
  t : IsLimit A
  L : LiftableCone F G A
  h : IsLimit L.liftedCone
  B : Cone F
  j : D
abbrev JFNewCat3243QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3243QData C
open Classical in
noncomputable abbrev JFNewCat3243QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3243QInputOf C) : (letI := S.d; S.B.pt ⟶ S.F.obj S.j) := letI := S.d; letI := S.u; let p := LiftsToLimit.mk (t := S.t) (LiftableCone.mk (K := S.F) (F := S.G) (c := S.A) S.L.liftedCone S.L.validLift) S.h; p.makesLimit.lift S.B ≫ p.liftedCone.π.app S.j
open Classical in
noncomputable abbrev JFNewCat3243QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3243QInputOf C) : (letI := S.d; S.B.pt ⟶ S.F.obj S.j) := letI := S.d; S.B.π.app S.j
end LiftedLimitComponent
section LiftedColimitComponent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3244QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  U : Type
  [u : Leanify.Types.SmallCategory U]
  F : D ⥤ C
  G : C ⥤ U
  A : Cocone (F ⋙ G)
  t : IsColimit A
  L : LiftableCocone F G A
  h : IsColimit L.liftedCocone
  B : Cocone F
  j : D
abbrev JFNewCat3244QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3244QData C
open Classical in
noncomputable abbrev JFNewCat3244QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3244QInputOf C) : (letI := S.d; S.F.obj S.j ⟶ S.B.pt) := letI := S.d; letI := S.u; let p := LiftsToColimit.mk (t := S.t) (LiftableCocone.mk (K := S.F) (F := S.G) (c := S.A) S.L.liftedCocone S.L.validLift) S.h; p.liftedCocone.ι.app S.j ≫ p.makesColimit.desc S.B
open Classical in
noncomputable abbrev JFNewCat3244QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3244QInputOf C) : (letI := S.d; S.F.obj S.j ⟶ S.B.pt) := letI := S.d; S.B.ι.app S.j
end LiftedColimitComponent
section ConeDiagramComposition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3245QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  U : Type
  [u : Leanify.Types.SmallCategory U]
  F : D ⥤ U ⥤ C
  A : DiagramOfCones F
  X : D
  Y : D
  Z : D
  f : X ⟶ Y
  g : Y ⟶ Z
abbrev JFNewCat3245QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3245QData C
open Classical in
noncomputable abbrev JFNewCat3245QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3245QInputOf C) : (letI := S.d; letI := S.u; (S.A.obj S.X).pt ⟶ (S.A.obj S.Z).pt) := letI := S.d; letI := S.u; let p := DiagramOfCones.mk (F := S.F) S.A.obj S.A.map S.A.id S.A.comp; (p.map (S.f ≫ S.g)).hom
open Classical in
noncomputable abbrev JFNewCat3245QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3245QInputOf C) : (letI := S.d; letI := S.u; (S.A.obj S.X).pt ⟶ (S.A.obj S.Z).pt) := letI := S.d; letI := S.u; (S.A.map S.f).hom ≫ (S.A.map S.g).hom
end ConeDiagramComposition
section CoconeDiagramComposition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3246QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  U : Type
  [u : Leanify.Types.SmallCategory U]
  F : D ⥤ U ⥤ C
  A : DiagramOfCocones F
  X : D
  Y : D
  Z : D
  f : X ⟶ Y
  g : Y ⟶ Z
abbrev JFNewCat3246QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3246QData C
open Classical in
noncomputable abbrev JFNewCat3246QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3246QInputOf C) : (letI := S.d; letI := S.u; (S.A.obj S.X).pt ⟶ (S.A.obj S.Z).pt) := letI := S.d; letI := S.u; let p := DiagramOfCocones.mk (F := S.F) S.A.obj S.A.map S.A.id S.A.comp; (p.map (S.f ≫ S.g)).hom
open Classical in
noncomputable abbrev JFNewCat3246QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3246QInputOf C) : (letI := S.d; letI := S.u; (S.A.obj S.X).pt ⟶ (S.A.obj S.Z).pt) := letI := S.d; letI := S.u; (S.A.map S.f).hom ≫ (S.A.map S.g).hom
end CoconeDiagramComposition
section LeftResolutionComponent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3247QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  W : MorphismProperty D
  V : MorphismProperty C
  F : LocalizerMorphism W V
  X : C
  A : F.LeftResolution X
  B : F.LeftResolution X
  t : A.Hom B
abbrev JFNewCat3247QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3247QData C
open Classical in
noncomputable abbrev JFNewCat3247QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3247QInputOf C) : (letI := S.d; S.F.functor.obj S.A.X₁ ⟶ S.X) := letI := S.d; let A := LocalizerMorphism.LeftResolution.mk (Φ := S.F) (X₁ := S.A.X₁) S.A.w S.A.hw; let t := LocalizerMorphism.LeftResolution.Hom.mk (L := A) (L' := S.B) S.t.f S.t.comm; S.F.functor.map t.f ≫ S.B.w
open Classical in
noncomputable abbrev JFNewCat3247QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3247QInputOf C) : (letI := S.d; S.F.functor.obj S.A.X₁ ⟶ S.X) := letI := S.d; S.A.w
end LeftResolutionComponent
section RightResolutionComponent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3248QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  W : MorphismProperty D
  V : MorphismProperty C
  F : LocalizerMorphism W V
  X : C
  A : F.RightResolution X
  B : F.RightResolution X
  t : A.Hom B
abbrev JFNewCat3248QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3248QData C
open Classical in
noncomputable abbrev JFNewCat3248QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3248QInputOf C) : (letI := S.d; S.X ⟶ S.F.functor.obj S.B.X₁) := letI := S.d; let A := LocalizerMorphism.RightResolution.mk (Φ := S.F) (X₁ := S.A.X₁) S.A.w S.A.hw; let t := LocalizerMorphism.RightResolution.Hom.mk (R := A) (R' := S.B) S.t.f S.t.comm; A.w ≫ S.F.functor.map t.f
open Classical in
noncomputable abbrev JFNewCat3248QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3248QInputOf C) : (letI := S.d; S.X ⟶ S.F.functor.obj S.B.X₁) := letI := S.d; S.B.w
end RightResolutionComponent
section NormalMonoZeroComposite
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3249QData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : HasZeroMorphisms C]
  X : C
  Y : C
  f : X ⟶ Y
  t : NormalMono f
abbrev JFNewCat3249QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3249QData C
open Classical in
noncomputable abbrev JFNewCat3249QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3249QInputOf C) : (letI := S.h; S.X ⟶ S.t.Z) := letI := S.h; S.f ≫ (NormalMono.mk (f := S.f) S.t.Z S.t.g S.t.w S.t.isLimit).g
open Classical in
noncomputable abbrev JFNewCat3249QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3249QInputOf C) : (letI := S.h; S.X ⟶ S.t.Z) := letI := S.h; 0
end NormalMonoZeroComposite
section NormalEpiZeroComposite
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3250QData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : HasZeroMorphisms C]
  X : C
  Y : C
  f : X ⟶ Y
  t : NormalEpi f
abbrev JFNewCat3250QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3250QData C
open Classical in
noncomputable abbrev JFNewCat3250QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3250QInputOf C) : (letI := S.h; S.t.W ⟶ S.Y) := letI := S.h; (NormalEpi.mk (f := S.f) S.t.W S.t.g S.t.w S.t.isColimit).g ≫ S.f
open Classical in
noncomputable abbrev JFNewCat3250QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3250QInputOf C) : (letI := S.h; S.t.W ⟶ S.Y) := letI := S.h; 0
end NormalEpiZeroComposite
section RestrictedSpanComparison
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3251QData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  V : MorphismProperty C
  X : C
  Y : C
  A : Span W V X Y
  B : Span W V X Y
  t : A.Hom B
abbrev JFNewCat3251QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3251QData C
open Classical in
noncomputable abbrev JFNewCat3251QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3251QInputOf C) : S.A.apex ⟶ S.X := let a := Span.mk (Wₗ := S.W) (Wᵣ := S.V) S.A.apex S.A.l S.A.r S.A.wl S.A.wr; (Span.Hom.mk (S₁ := a) (S₂ := S.B) S.t.hom S.t.hom_l S.t.hom_r).hom ≫ S.B.l
open Classical in
noncomputable abbrev JFNewCat3251QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3251QInputOf C) : S.A.apex ⟶ S.X := S.A.l
end RestrictedSpanComparison
section RetractIdempotence
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3252QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  i : X ⟶ Y
  r : Y ⟶ X
  h : i ≫ r = 𝟙 X
abbrev JFNewCat3252QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3252QData C
open Classical in
noncomputable abbrev JFNewCat3252QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3252QInputOf C) : S.Y ⟶ S.Y := let t := Retract.mk S.i S.r S.h; (t.r ≫ t.i) ≫ (t.r ≫ t.i)
open Classical in
noncomputable abbrev JFNewCat3252QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3252QInputOf C) : S.Y ⟶ S.Y := S.r ≫ S.i
end RetractIdempotence
section CoveringFamilyOverlapEquation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3253QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreZeroHypercover.{0} X
  i : E.I₀
  j : E.I₀
  t : E.Relation i j
abbrev JFNewCat3253QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3253QData C
open Classical in
noncomputable abbrev JFNewCat3253QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3253QInputOf C) : S.t.obj ⟶ S.X := let e := PreZeroHypercover.mk S.E.I₀ S.E.X S.E.f; let t := PreZeroHypercover.Relation.mk (E := e) (i := S.i) (j := S.j) S.t.obj S.t.fst S.t.snd S.t.w; t.fst ≫ e.f S.i
open Classical in
noncomputable abbrev JFNewCat3253QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3253QInputOf C) : S.t.obj ⟶ S.X := S.t.snd ≫ S.E.f S.j
end CoveringFamilyOverlapEquation
section OneHypercoverOverlap
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3254QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  J : GrothendieckTopology C
  E : GrothendieckTopology.OneHypercover.{0} J X
  i : E.I₀
  j : E.I₀
  k : E.I₁ i j
abbrev JFNewCat3254QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3254QData C
open Classical in
noncomputable abbrev JFNewCat3254QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3254QInputOf C) : S.E.Y S.k ⟶ S.X := let a := PreOneHypercover.mk S.E.toPreZeroHypercover S.E.I₁ S.E.Y S.E.p₁ S.E.p₂ S.E.w; let e := GrothendieckTopology.OneHypercover.mk (J := S.J) a S.E.mem₀ S.E.mem₁; e.p₁ S.k ≫ e.f S.i
open Classical in
noncomputable abbrev JFNewCat3254QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3254QInputOf C) : S.E.Y S.k ⟶ S.X := S.E.p₂ S.k ≫ S.E.f S.j
end OneHypercoverOverlap
section HypercoverHomotopyRestriction
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3255QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreOneHypercover.{0} X
  F : PreOneHypercover.{0} X
  f : PreOneHypercover.Hom E F
  g : PreOneHypercover.Hom E F
  t : PreOneHypercover.Homotopy f g
  i : E.I₀
abbrev JFNewCat3255QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3255QData C
open Classical in
noncomputable abbrev JFNewCat3255QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3255QInputOf C) : S.E.X S.i ⟶ S.F.X (S.f.s₀ S.i) := let f := PreOneHypercover.Hom.mk (E := S.E) (F := S.F) S.f.toHom S.f.s₁ S.f.h₁ S.f.w₁₁ S.f.w₁₂; let t := PreOneHypercover.Homotopy.mk (f := f) (g := S.g) S.t.H S.t.a S.t.wl S.t.wr; t.a S.i ≫ S.F.p₁ (t.H S.i)
open Classical in
noncomputable abbrev JFNewCat3255QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3255QInputOf C) : S.E.X S.i ⟶ S.F.X (S.f.s₀ S.i) := S.f.h₀ S.i
end HypercoverHomotopyRestriction
section PresieveCompositeArrow
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3256QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Z : C
  P : Presieve X
  R : ⦃Y : C⦄ → ⦃f : Y ⟶ X⦄ → P f → Presieve Y
  h : Z ⟶ X
  t : Presieve.BindStruct P R h
abbrev JFNewCat3256QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3256QData C
open Classical in
noncomputable abbrev JFNewCat3256QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3256QInputOf C) : S.Z ⟶ S.X := let t := Presieve.BindStruct.mk (S := S.P) (R := S.R) (h := S.h) S.t.Y S.t.g S.t.f S.t.hf S.t.hg S.t.fac; t.g ≫ t.f
open Classical in
noncomputable abbrev JFNewCat3256QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3256QInputOf C) : S.Z ⟶ S.X := S.h
end PresieveCompositeArrow
section PresieveImageFactorization
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3257QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : D ⥤ C
  X : D
  P : Presieve X
  Y : C
  f : Y ⟶ F.obj X
  t : Presieve.FunctorPushforwardStructure F P f
abbrev JFNewCat3257QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3257QData C
open Classical in
noncomputable abbrev JFNewCat3257QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3257QInputOf C) : (letI := S.d; S.Y ⟶ S.F.obj S.X) := letI := S.d; let t := Presieve.FunctorPushforwardStructure.mk (F := S.F) (S := S.P) (f := S.f) S.t.preobj S.t.premap S.t.lift S.t.cover S.t.fac; let c := Presieve.CoverByImageStructure.mk (G := S.F) (f := S.f) t.preobj t.lift (S.F.map t.premap) t.fac.symm; c.lift ≫ c.map
open Classical in
noncomputable abbrev JFNewCat3257QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3257QInputOf C) : (letI := S.d; S.Y ⟶ S.F.obj S.X) := S.f
end PresieveImageFactorization
section CoverageRefinementExistence
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3258QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : Y ⟶ X
  P : Presieve X
  J : CategoryTheory.Coverage C
  h : P ∈ J.coverings X
abbrev JFNewCat3258QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3258QData C
open Classical in
noncomputable abbrev JFNewCat3258QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3258QInputOf C) : Prop := let j := CategoryTheory.Coverage.mk (Precoverage.mk S.J.coverings) S.J.pullback; ∃ T ∈ j.coverings S.Y, T.FactorsThruAlong S.P S.f
end CoverageRefinementExistence
section PretopologyBaseChange
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3259QData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : HasPullbacks C]
  X : C
  Y : C
  f : Y ⟶ X
  P : Presieve X
  J : Pretopology C
  h : P ∈ J.coverings X
abbrev JFNewCat3259QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3259QData C
open Classical in
noncomputable abbrev JFNewCat3259QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3259QInputOf C) : Prop := letI := S.p; let j := Pretopology.mk S.J.toPrecoverage S.J.has_isos S.J.pullbacks S.J.transitive; Presieve.pullbackArrows S.f S.P ∈ j.coverings S.Y
end PretopologyBaseChange
section GroupCocycleComposition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3260QData (C : Type) [Leanify.Types.SmallCategory C] where
  G : Cᵒᵖ ⥤ GrpCat.{0}
  I : Type
  U : I → C
  i : I
  j : I
  k : I
  T : C
  a : T ⟶ U i
  b : T ⟶ U j
  c : T ⟶ U k
  t : PresheafOfGroups.OneCocycle G U
abbrev JFNewCat3260QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3260QData C
open Classical in
noncomputable abbrev JFNewCat3260QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3260QInputOf C) : Prop := let t := PresheafOfGroups.OneCocycle.mk (PresheafOfGroups.OneCochain.mk (G := S.G) (U := S.U) S.t.ev S.t.ev_precomp) S.t.ev_trans; t.ev S.i S.j S.a S.b * t.ev S.j S.k S.b S.c = t.ev S.i S.k S.a S.c
end GroupCocycleComposition
section HypercoverFamilyShrink
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3261QData (C : Type) [Leanify.Types.SmallCategory C] where
  F : PreZeroHypercoverFamily C
  X : C
  E : PreZeroHypercover.{0} X
  h : F.property E
abbrev JFNewCat3261QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3261QData C
open Classical in
noncomputable abbrev JFNewCat3261QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3261QInputOf C) : Prop := let f := PreZeroHypercoverFamily.mk S.F.property S.F.iff_shrink; f.property S.E.shrink
end HypercoverFamilyShrink
section InternalSymmetryProjection
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3262QData (C : Type) [Leanify.Types.SmallCategory C] where
  R : C
  X : C
  p : R ⟶ X
  q : R ⟶ X
  t : SymmetricRelation p q
abbrev JFNewCat3262QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3262QData C
open Classical in
noncomputable abbrev JFNewCat3262QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3262QInputOf C) : S.R ⟶ S.X := (SymmetricRelation.mk (p₁ := S.p) (p₂ := S.q) S.t.toJointlyMono₂ S.t.s S.t.symmetry₁ S.t.symmetry₂).s ≫ S.p
open Classical in
noncomputable abbrev JFNewCat3262QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3262QInputOf C) : S.R ⟶ S.X := S.q
end InternalSymmetryProjection
section InternalTransitivityProjection
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3263QData (C : Type) [Leanify.Types.SmallCategory C] where
  R : C
  X : C
  p : R ⟶ X
  q : R ⟶ X
  t : TransitiveRelation p q
abbrev JFNewCat3263QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3263QData C
open Classical in
noncomputable abbrev JFNewCat3263QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3263QInputOf C) : S.t.c.pt ⟶ S.X := (TransitiveRelation.mk (p₁ := S.p) (p₂ := S.q) S.t.toJointlyMono₂ S.t.c S.t.isLimit S.t.t S.t.transitivity₁ S.t.transitivity₂).t ≫ S.q
open Classical in
noncomputable abbrev JFNewCat3263QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3263QInputOf C) : S.t.c.pt ⟶ S.X := S.t.c.snd ≫ S.q
end InternalTransitivityProjection
section InternalRelationDiagonal
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3264QData (C : Type) [Leanify.Types.SmallCategory C] where
  R : C
  X : C
  p : R ⟶ X
  q : R ⟶ X
  t : EquivalenceRelation p q
abbrev JFNewCat3264QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3264QData C
open Classical in
noncomputable abbrev JFNewCat3264QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3264QInputOf C) : S.X ⟶ S.X := let r := ReflexiveRelation.mk (p₁ := S.p) (p₂ := S.q) S.t.toJointlyMono₂ S.t.r S.t.reflexivity₁ S.t.reflexivity₂; let e := EquivalenceRelation.mk r S.t.s S.t.symmetry₁ S.t.symmetry₂ S.t.c S.t.isLimit S.t.t S.t.transitivity₁ S.t.transitivity₂; e.r ≫ S.p
open Classical in
noncomputable abbrev JFNewCat3264QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3264QInputOf C) : S.X ⟶ S.X := 𝟙 _
end InternalRelationDiagonal
section EffectiveRelationQuotient
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3265QData (C : Type) [Leanify.Types.SmallCategory C] where
  R : C
  X : C
  p : R ⟶ X
  q : R ⟶ X
  t : UniversallyEffectiveEquivalenceRelation p q
abbrev JFNewCat3265QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3265QData C
open Classical in
noncomputable abbrev JFNewCat3265QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3265QInputOf C) : S.R ⟶ S.t.B := let e := EffectiveEquivalenceRelation.mk S.t.toEquivalenceRelation S.t.B S.t.π S.t.isKernelPair S.t.isPushout; let u := UniversallyEffectiveEquivalenceRelation.mk e S.t.universally_effectiveEpi_π; S.p ≫ u.π
open Classical in
noncomputable abbrev JFNewCat3265QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3265QInputOf C) : S.R ⟶ S.t.B := S.q ≫ S.t.π
end EffectiveRelationQuotient
section LeftArrowHomotopyDifference
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3266QData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : Preadditive C]
  u : Arrow C
  v : Arrow C
  f : u ⟶ v
  g : u ⟶ v
  t : Arrow.LeftHomotopy f g
abbrev JFNewCat3266QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3266QData C
open Classical in
noncomputable abbrev JFNewCat3266QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3266QInputOf C) : S.u.left ⟶ S.v.left := letI := S.h; let t := Arrow.LeftHomotopy.mk (f := S.f) (g := S.g) S.t.hom S.t.comm; S.u.hom ≫ t.hom
open Classical in
noncomputable abbrev JFNewCat3266QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3266QInputOf C) : S.u.left ⟶ S.v.left := letI := S.h; S.f.left - S.g.left
end LeftArrowHomotopyDifference
section RightArrowHomotopyDifference
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3267QData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : Preadditive C]
  u : Arrow C
  v : Arrow C
  f : u ⟶ v
  g : u ⟶ v
  t : Arrow.RightHomotopy f g
abbrev JFNewCat3267QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3267QData C
open Classical in
noncomputable abbrev JFNewCat3267QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3267QInputOf C) : S.u.right ⟶ S.v.right := letI := S.h; let t := Arrow.RightHomotopy.mk (f := S.f) (g := S.g) S.t.hom S.t.comm; t.hom ≫ S.v.hom
open Classical in
noncomputable abbrev JFNewCat3267QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3267QInputOf C) : S.u.right ⟶ S.v.right := letI := S.h; S.f.right - S.g.right
end RightArrowHomotopyDifference
section ActionEquivarianceComponent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3268QData (C : Type) [Leanify.Types.SmallCategory C] where
  M : Type
  [m : Monoid M]
  A : Action C M
  B : Action C M
  t : Action.Hom A B
  g : M
abbrev JFNewCat3268QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3268QData C
open Classical in
noncomputable abbrev JFNewCat3268QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3268QInputOf C) : (letI := S.m; S.A.V ⟶ S.B.V) := letI := S.m; S.A.ρ S.g ≫ (Action.Hom.mk (M := S.A) (N := S.B) S.t.hom S.t.comm).hom
open Classical in
noncomputable abbrev JFNewCat3268QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3268QInputOf C) : (letI := S.m; S.A.V ⟶ S.B.V) := letI := S.m; S.t.hom ≫ S.B.ρ S.g
end ActionEquivarianceComponent
section SubgroupoidInverseMembership
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3269QData (C : Type) where
  [g : Groupoid.{0} C]
  H : Subgroupoid C
  X : C
  Y : C
  p : X ⟶ Y
  h : p ∈ H.arrows X Y
abbrev JFNewCat3269QInputOf (C : Type) := JFNewCat3269QData C
open Classical in
noncomputable abbrev JFNewCat3269QLawOf {C : Type} (S : JFNewCat3269QInputOf C) : Prop := letI := S.g; let H := Subgroupoid.mk S.H.arrows S.H.inv S.H.mul; Groupoid.inv S.p ∈ H.arrows S.Y S.X
end SubgroupoidInverseMembership
section GroupoidInverseSection
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3270QData (C : Type) [Leanify.Types.SmallCategory C] where
  v : {X Y : C} → (X ⟶ Y) → (Y ⟶ X)
  l : ∀ {X Y : C} (f : X ⟶ Y), v f ≫ f = 𝟙 Y
  r : ∀ {X Y : C} (f : X ⟶ Y), f ≫ v f = 𝟙 X
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFNewCat3270QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3270QData C
open Classical in
noncomputable abbrev JFNewCat3270QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3270QInputOf C) : S.X ⟶ S.X := let g := Groupoid.mk (obj := C) S.v S.l S.r; S.f ≫ g.inv S.f
open Classical in
noncomputable abbrev JFNewCat3270QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3270QInputOf C) : S.X ⟶ S.X := 𝟙 _
end GroupoidInverseSection

section
structure JBRingNormLayersOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  p : AlgebraNorm ℝ ℂ
  a : ℂ
  b : ℂ
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBRingNormLayersFirstOf (z : JBRingNormLayersOf E) : E :=
  AlgebraNorm.mk (RingNorm.mk (RingSeminorm.mk z.p.toAddGroupSeminorm z.p.mul_le') z.p.eq_zero_of_map_eq_zero') z.p.smul' z.a • z.x
noncomputable abbrev JBRingNormLayersSecondOf (z : JBRingNormLayersOf E) : E :=
  Seminorm.mk z.p.toAddGroupSeminorm z.p.smul' z.a • z.x
noncomputable abbrev JBRingNormLayersTest0Of (z : JBRingNormLayersOf E) : Prop :=
  AlgebraNorm.mk (RingNorm.mk (RingSeminorm.mk z.p.toAddGroupSeminorm z.p.mul_le') z.p.eq_zero_of_map_eq_zero') z.p.smul' (z.a * z.b) ≤ z.p z.a * z.p z.b
end
section
structure JBMultiplicativeNormLayersOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  p : MulAlgebraNorm ℝ ℂ
  a : ℂ
  b : ℂ
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBMultiplicativeNormLayersFirstOf (z : JBMultiplicativeNormLayersOf E) : E :=
  MulAlgebraNorm.mk (MulRingNorm.mk (MulRingSeminorm.mk z.p.toAddGroupSeminorm z.p.map_one' z.p.map_mul') z.p.eq_zero_of_map_eq_zero') z.p.smul' z.a • z.x
noncomputable abbrev JBMultiplicativeNormLayersSecondOf (z : JBMultiplicativeNormLayersOf E) : E :=
  z.p z.a • z.x
noncomputable abbrev JBMultiplicativeNormLayersTest0Of (z : JBMultiplicativeNormLayersOf E) : Prop :=
  MulAlgebraNorm.mk (MulRingNorm.mk (MulRingSeminorm.mk z.p.toAddGroupSeminorm z.p.map_one' z.p.map_mul') z.p.eq_zero_of_map_eq_zero') z.p.smul' (z.a * z.b) = z.p z.a * z.p z.b
end
section
structure JBGroupNormComparisonOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  p : GroupNorm (Multiplicative E)
  q : NonarchAddGroupNorm E
  x : E
  y : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBGroupNormComparisonPointOf (z : JBGroupNormComparisonOf E) : E :=
  z.x
noncomputable abbrev JBGroupNormComparisonTest0Of (z : JBGroupNormComparisonOf E) : Prop :=
  GroupNorm.mk (GroupSeminorm.mk z.p z.p.map_one' z.p.mul_le' z.p.inv') z.p.eq_one_of_map_eq_zero' (Multiplicative.ofAdd z.x * Multiplicative.ofAdd z.y) ≤ z.p (Multiplicative.ofAdd z.x) + z.p (Multiplicative.ofAdd z.y)
noncomputable abbrev JBGroupNormComparisonTest1Of (z : JBGroupNormComparisonOf E) : Prop :=
  NonarchAddGroupNorm.mk (NonarchAddGroupSeminorm.mk z.q.toZeroHom z.q.add_le_max' z.q.neg') z.q.eq_zero_of_map_eq_zero' (z.x + z.y) ≤ max (z.q z.x) (z.q z.y)
end
section
structure JBNormalOpenGroupsOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  h : AddSubgroup E
  ho : IsOpen (h : Set E)
  hc : IsClosed (h : Set E)
  hn : h.Normal
  k : Subgroup (Multiplicative E)
  ko : IsOpen (k : Set (Multiplicative E))
  kn : k.Normal
  x : E
  hx : x ∈ h
  kx : Multiplicative.ofAdd x ∈ k
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBNormalOpenGroupsPointOf (z : JBNormalOpenGroupsOf E) : E :=
  z.x
noncomputable abbrev JBNormalOpenGroupsTest0Of (z : JBNormalOpenGroupsOf E) : Prop :=
  -z.x ∈ OpenNormalAddSubgroup.mk (OpenAddSubgroup.mk z.h z.ho) z.hn ∧ -z.x ∈ ClosedAddSubgroup.mk z.h z.hc
noncomputable abbrev JBNormalOpenGroupsTest1Of (z : JBNormalOpenGroupsOf E) : Prop :=
  (Multiplicative.ofAdd z.x)⁻¹ ∈ OpenNormalSubgroup.mk (OpenSubgroup.mk z.k z.ko) z.kn
end
section
structure JBHomotopyWithAssemblyOf (E : Type) [TopologicalSpace E] where
  f : ContinuousMap E E
  g : ContinuousMap E E
  P : ContinuousMap E E → Prop
  h : ContinuousMap.HomotopyWith f g P
  t : unitInterval
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBHomotopyWithAssemblyFirstOf (z : JBHomotopyWithAssemblyOf E) : E :=
  ContinuousMap.HomotopyWith.mk (P := z.P) (ContinuousMap.Homotopy.mk (f₀ := z.f) (f₁ := z.g) z.h.toContinuousMap z.h.map_zero_left z.h.map_one_left) z.h.prop' (z.t,z.x)
noncomputable abbrev JBHomotopyWithAssemblySecondOf (z : JBHomotopyWithAssemblyOf E) : E :=
  z.h (z.t,z.x)
noncomputable abbrev JBHomotopyWithAssemblyTest0Of (z : JBHomotopyWithAssemblyOf E) : Prop :=
  ContinuousMap.Homotopy.mk (f₀ := z.f) (f₁ := z.g) z.h.toContinuousMap z.h.map_zero_left z.h.map_one_left (0,z.x) = z.f z.x ∧ ContinuousMap.Homotopy.mk (f₀ := z.f) (f₁ := z.g) z.h.toContinuousMap z.h.map_zero_left z.h.map_one_left (1,z.x) = z.g z.x
end
section
structure JBSpectralPointOf (E : Type) [TopologicalSpace E] where
  f : SpectralMap E E
  x : E
  u : TopologicalSpace.Opens E
  h : f x ∈ u
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBSpectralPointFirstOf (z : JBSpectralPointOf E) : E :=
  SpectralMap.mk z.f z.f.spectral' z.x
noncomputable abbrev JBSpectralPointSecondOf (z : JBSpectralPointOf E) : E :=
  z.f z.x
noncomputable abbrev JBSpectralPointTest0Of (z : JBSpectralPointOf E) : Prop :=
  SpectralMap.mk z.f z.f.spectral' z.x ∈ TopologicalSpace.OpenNhdsOf.mk (x := z.f z.x) z.u z.h
end
section
structure JBAdditiveGroupDistancesOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  x : E
  y : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBAdditiveGroupDistancesPointOf (z : JBAdditiveGroupDistancesOf E) : E :=
  z.x
noncomputable abbrev JBAdditiveGroupDistancesTest0Of (z : JBAdditiveGroupDistancesOf E) : Prop :=
  @dist E (NormedAddCommGroup.mk NormedAddCommGroup.dist_eq : NormedAddCommGroup E).toMetricSpace.toDist z.x z.y = @dist E (NormedAddGroup.mk NormedAddGroup.dist_eq : NormedAddGroup E).toMetricSpace.toDist z.y z.x
noncomputable abbrev JBAdditiveGroupDistancesTest1Of (z : JBAdditiveGroupDistancesOf E) : Prop :=
  @dist E (SeminormedAddCommGroup.mk SeminormedAddCommGroup.dist_eq : SeminormedAddCommGroup E).toPseudoMetricSpace.toDist z.x z.y = @dist E (SeminormedAddGroup.mk SeminormedAddGroup.dist_eq : SeminormedAddGroup E).toPseudoMetricSpace.toDist z.y z.x
end
section
structure JBMultiplicativeGroupDistancesOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  x : E
  y : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBMultiplicativeGroupDistancesPointOf (z : JBMultiplicativeGroupDistancesOf E) : E :=
  z.x
noncomputable abbrev JBMultiplicativeGroupDistancesTest0Of (z : JBMultiplicativeGroupDistancesOf E) : Prop :=
  @dist (Multiplicative E) (NormedCommGroup.mk NormedCommGroup.dist_eq : NormedCommGroup (Multiplicative E)).toMetricSpace.toDist (Multiplicative.ofAdd z.x) (Multiplicative.ofAdd z.y) = @dist (Multiplicative E) (NormedGroup.mk NormedGroup.dist_eq : NormedGroup (Multiplicative E)).toMetricSpace.toDist (Multiplicative.ofAdd z.y) (Multiplicative.ofAdd z.x)
noncomputable abbrev JBMultiplicativeGroupDistancesTest1Of (z : JBMultiplicativeGroupDistancesOf E) : Prop :=
  @dist (Multiplicative E) (SeminormedCommGroup.mk SeminormedCommGroup.dist_eq : SeminormedCommGroup (Multiplicative E)).toPseudoMetricSpace.toDist (Multiplicative.ofAdd z.x) (Multiplicative.ofAdd z.y) = @dist (Multiplicative E) (SeminormedGroup.mk SeminormedGroup.dist_eq : SeminormedGroup (Multiplicative E)).toPseudoMetricSpace.toDist (Multiplicative.ofAdd z.y) (Multiplicative.ofAdd z.x)
end
section
structure JBVectorTorsorNormOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  x : E
  y : E
  r : ℝ
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBVectorTorsorNormPointOf (z : JBVectorTorsorNormOf E) : E :=
  z.x
noncomputable abbrev JBVectorTorsorNormTest0Of (z : JBVectorTorsorNormOf E) : Prop :=
  dist z.x z.y = @norm E (Norm.mk norm) (@VSub.vsub E E (NormedAddTorsor.mk (dist_eq_norm_vsub E) : NormedAddTorsor E E).toAddTorsor.toVSub z.x z.y)
noncomputable abbrev JBVectorTorsorNormTest1Of (z : JBVectorTorsorNormOf E) : Prop :=
  ‖@SMul.smul ℝ E (NormedSpace.mk norm_smul_le : NormedSpace ℝ E).toModule.toSMul z.r z.x‖ ≤ ‖z.r‖ * ‖z.x‖
end
section
structure JBExtendedMagnitudeOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  x : E
  y : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBExtendedMagnitudePointOf (z : JBExtendedMagnitudeOf E) : E :=
  z.x
noncomputable abbrev JBExtendedMagnitudeTest0Of (z : JBExtendedMagnitudeOf E) : Prop :=
  @enorm E (ENorm.mk enorm) z.x = (@nnnorm E (NNNorm.mk nnnorm) z.x : ENNReal)
noncomputable abbrev JBExtendedMagnitudeTest1Of (z : JBExtendedMagnitudeOf E) : Prop :=
  @edist E (EDist.mk edist) z.x z.y = (@nndist E (NNDist.mk nndist) z.x z.y : ENNReal)
end
section
structure JBRingNormControlOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  a : ℂ
  b : ℂ
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBRingNormControlPointOf (z : JBRingNormControlOf E) : E :=
  z.x
noncomputable abbrev JBRingNormControlTest0Of (z : JBRingNormControlOf E) : Prop :=
  @norm ℂ (@NormedCommRing.mk ℂ (NormedRing.mk NormedRing.dist_eq norm_mul_le) mul_comm).toNormedRing.toNorm (z.a * z.b) * ‖z.x‖ ≤ ‖z.a‖ * ‖z.b‖ * ‖z.x‖
noncomputable abbrev JBRingNormControlTest1Of (z : JBRingNormControlOf E) : Prop :=
  @norm ℂ (@SeminormedCommRing.mk ℂ (SeminormedRing.mk SeminormedRing.dist_eq norm_mul_le) mul_comm).toSeminormedRing.toNorm (z.a * z.b) * ‖z.x‖ ≤ ‖z.a‖ * ‖z.b‖ * ‖z.x‖
end
section
structure JBNonUnitalRingNormControlOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  a : ℂ
  b : ℂ
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBNonUnitalRingNormControlPointOf (z : JBNonUnitalRingNormControlOf E) : E :=
  z.x
noncomputable abbrev JBNonUnitalRingNormControlTest0Of (z : JBNonUnitalRingNormControlOf E) : Prop :=
  @norm ℂ (@NonUnitalNormedCommRing.mk ℂ (NonUnitalNormedRing.mk NonUnitalNormedRing.dist_eq norm_mul_le) mul_comm).toNonUnitalNormedRing.toNorm (z.a * z.b) * ‖z.x‖ ≤ ‖z.a‖ * ‖z.b‖ * ‖z.x‖
noncomputable abbrev JBNonUnitalRingNormControlTest1Of (z : JBNonUnitalRingNormControlOf E) : Prop :=
  @norm ℂ (@NonUnitalSeminormedCommRing.mk ℂ (NonUnitalSeminormedRing.mk NonUnitalSeminormedRing.dist_eq norm_mul_le) mul_comm).toNonUnitalSeminormedRing.toNorm (z.a * z.b) * ‖z.x‖ ≤ ‖z.a‖ * ‖z.b‖ * ‖z.x‖
end
section
structure JBAssembledFieldNormOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  z : ℂ
  r : ℝ
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBAssembledFieldNormPointOf (z : JBAssembledFieldNormOf E) : E :=
  z.x
noncomputable abbrev JBAssembledFieldNormTest0Of (z : JBAssembledFieldNormOf E) : Prop :=
  @norm ℂ (@NontriviallyNormedField.mk ℂ (NormedField.mk NormedField.dist_eq norm_mul) NontriviallyNormedField.non_trivial).toNormedField.toNorm (z.z * z.z) • z.x = (@norm ℂ (NormedDivisionRing.mk NormedDivisionRing.dist_eq norm_mul : NormedDivisionRing ℂ).toNorm z.z * @norm ℂ (NormedDivisionRing.mk NormedDivisionRing.dist_eq norm_mul : NormedDivisionRing ℂ).toNorm z.z) • z.x
noncomputable abbrev JBAssembledFieldNormTest1Of (z : JBAssembledFieldNormOf E) : Prop :=
  ‖@SMul.smul ℝ ℂ (NormedAlgebra.mk norm_smul_le : NormedAlgebra ℝ ℂ).toAlgebra.toSMul z.r z.z‖ ≤ ‖z.r‖ * ‖z.z‖
end
section InternalMonoidUnitMap
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3271QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  A : Mon C
  B : Mon C
  f : A.X ⟶ B.X
  [q : IsMonHom f]
abbrev JFNewCat3271QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3271QData C
open Classical in
noncomputable abbrev JFNewCat3271QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3271QInputOf C) : (letI := S.m; MonoidalCategoryStruct.tensorUnit C ⟶ S.B.X) := letI := S.m; letI := S.q; let t := Mon.Hom.mk (M := S.A) (N := S.B) S.f; MonObj.one ≫ t.hom
open Classical in
noncomputable abbrev JFNewCat3271QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3271QInputOf C) : (letI := S.m; MonoidalCategoryStruct.tensorUnit C ⟶ S.B.X) := letI := S.m; MonObj.one
end InternalMonoidUnitMap
section InternalAdditiveMonoidUnitMap
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3272QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  A : AddMon C
  B : AddMon C
  f : A.X ⟶ B.X
  [q : IsAddMonHom f]
abbrev JFNewCat3272QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3272QData C
open Classical in
noncomputable abbrev JFNewCat3272QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3272QInputOf C) : (letI := S.m; MonoidalCategoryStruct.tensorUnit C ⟶ S.B.X) := letI := S.m; letI := S.q; let t := AddMon.Hom.mk (M := S.A) (N := S.B) S.f; AddMonObj.zero ≫ t.hom
open Classical in
noncomputable abbrev JFNewCat3272QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3272QInputOf C) : (letI := S.m; MonoidalCategoryStruct.tensorUnit C ⟶ S.B.X) := letI := S.m; AddMonObj.zero
end InternalAdditiveMonoidUnitMap
section InternalRingUnitMap
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3273QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : CartesianMonoidalCategory C]
  [b : BraidedCategory C]
  A : RingObjCat C
  B : RingObjCat C
  f : A.X ⟶ B.X
  [q : CategoryTheory.IsRingHom f]
abbrev JFNewCat3273QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3273QData C
open Classical in
noncomputable abbrev JFNewCat3273QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3273QInputOf C) : (letI := S.m; letI := S.b; MonoidalCategoryStruct.tensorUnit C ⟶ S.B.X) := letI := S.m; letI := S.b; letI := S.q; let A := RingObjCat.mk S.A.X; let t := RingObjCat.Hom.mk (R₁ := A) (R₂ := S.B) S.f; MonObj.one ≫ t.hom
open Classical in
noncomputable abbrev JFNewCat3273QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3273QInputOf C) : (letI := S.m; letI := S.b; MonoidalCategoryStruct.tensorUnit C ⟶ S.B.X) := letI := S.m; letI := S.b; MonObj.one
end InternalRingUnitMap
section InternalCommutativeRingUnitMap
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3274QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : CartesianMonoidalCategory C]
  [b : BraidedCategory C]
  A : CommRingObjCat C
  B : CommRingObjCat C
  f : A.X ⟶ B.X
  [q : CategoryTheory.IsRingHom f]
abbrev JFNewCat3274QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3274QData C
open Classical in
noncomputable abbrev JFNewCat3274QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3274QInputOf C) : (letI := S.m; letI := S.b; MonoidalCategoryStruct.tensorUnit C ⟶ S.B.X) := letI := S.m; letI := S.b; letI := S.q; let A := CommRingObjCat.mk S.A.X; let t := CommRingObjCat.Hom.mk (R₁ := A) (R₂ := S.B) S.f; MonObj.one ≫ t.hom
open Classical in
noncomputable abbrev JFNewCat3274QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3274QInputOf C) : (letI := S.m; letI := S.b; MonoidalCategoryStruct.tensorUnit C ⟶ S.B.X) := letI := S.m; letI := S.b; MonObj.one
end InternalCommutativeRingUnitMap
section InternalComonoidCounit
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3275QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  A : Comon C
  B : Comon C
  f : A.X ⟶ B.X
  [q : IsComonHom f]
abbrev JFNewCat3275QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3275QData C
open Classical in
noncomputable abbrev JFNewCat3275QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3275QInputOf C) : (letI := S.m; S.A.X ⟶ MonoidalCategoryStruct.tensorUnit C) := letI := S.m; letI := S.q; let A := Comon.mk S.A.X; let t := Comon.Hom.mk (M := A) (N := S.B) S.f; t.hom ≫ ComonObj.counit
open Classical in
noncomputable abbrev JFNewCat3275QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3275QInputOf C) : (letI := S.m; S.A.X ⟶ MonoidalCategoryStruct.tensorUnit C) := letI := S.m; ComonObj.counit
end InternalComonoidCounit
section BimoduleLeftEquivariance
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3276QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  A : Mon C
  B : Mon C
  M : Bimod A B
  N : Bimod A B
  t : Bimod.Hom M N
abbrev JFNewCat3276QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3276QData C
open Classical in
noncomputable abbrev JFNewCat3276QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3276QInputOf C) : (letI := S.m; MonoidalCategoryStruct.tensorObj S.A.X S.M.X ⟶ S.N.X) := letI := S.m; let M := Bimod.mk (A := S.A) (B := S.B) S.M.X S.M.actLeft S.M.one_actLeft S.M.left_assoc S.M.actRight S.M.actRight_one S.M.right_assoc S.M.middle_assoc; let t := Bimod.Hom.mk (M := M) (N := S.N) S.t.hom S.t.left_act_hom S.t.right_act_hom; M.actLeft ≫ t.hom
open Classical in
noncomputable abbrev JFNewCat3276QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3276QInputOf C) : (letI := S.m; MonoidalCategoryStruct.tensorObj S.A.X S.M.X ⟶ S.N.X) := letI := S.m; MonoidalCategoryStruct.whiskerLeft S.A.X S.t.hom ≫ S.N.actLeft
end BimoduleLeftEquivariance
section CentralMapNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3277QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  A : Center C
  B : Center C
  t : Center.Hom A B
  U : C
abbrev JFNewCat3277QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3277QData C
open Classical in
noncomputable abbrev JFNewCat3277QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3277QInputOf C) : (letI := S.m; MonoidalCategoryStruct.tensorObj S.A.fst S.U ⟶ MonoidalCategoryStruct.tensorObj S.U S.B.fst) := letI := S.m; let t := Center.Hom.mk (X := S.A) (Y := S.B) S.t.f S.t.comm; let b := HalfBraiding.mk (X := S.B.fst) S.B.snd.β S.B.snd.monoidal S.B.snd.naturality; MonoidalCategoryStruct.whiskerRight t.f S.U ≫ (b.β S.U).hom
open Classical in
noncomputable abbrev JFNewCat3277QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3277QInputOf C) : (letI := S.m; MonoidalCategoryStruct.tensorObj S.A.fst S.U ⟶ MonoidalCategoryStruct.tensorObj S.U S.B.fst) := letI := S.m; (S.A.snd.β S.U).hom ≫ MonoidalCategoryStruct.whiskerLeft S.U S.t.f
end CentralMapNaturality
section SimplicialSpineReconstruction
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3278QData (C : Type) where
  X : SSet.{0}
  t : X.StrictSegal
  n : ℕ
  f : C → X.obj (op ⟨n⟩)
abbrev JFNewCat3278QInputOf (C : Type) := JFNewCat3278QData C
open Classical in
noncomputable abbrev JFNewCat3278QLawOf {C : Type} (S : JFNewCat3278QInputOf C) : Prop := let t := SSet.StrictSegal.mk (X := S.X) S.t.spineToSimplex S.t.spine_spineToSimplex S.t.spineToSimplex_spine; ∀ i : C, t.spineToSimplex (S.X.spine S.n (S.f i)) = S.f i
end SimplicialSpineReconstruction
section TruncatedSpineReconstruction
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3279QData (C : Type) where
  n : ℕ
  X : SSet.Truncated.{0} (n + 1)
  t : X.StrictSegal
  m : ℕ
  h : m ≤ n + 1
  f : C → X.Path m
abbrev JFNewCat3279QInputOf (C : Type) := JFNewCat3279QData C
open Classical in
noncomputable abbrev JFNewCat3279QLawOf {C : Type} (S : JFNewCat3279QInputOf C) : Prop := let t := SSet.Truncated.StrictSegal.mk (X := S.X) (fun m h => S.t.spineToSimplex m h) S.t.spine_spineToSimplex S.t.spineToSimplex_spine; ∀ i : C, S.X.spine S.m S.h (t.spineToSimplex S.m S.h (S.f i)) = S.f i
end TruncatedSpineReconstruction
section PointedSimplexRelationFace
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3280QData (C : Type) where
  X : SSet.{0}
  n : ℕ
  x : X.obj (op ⟨0⟩)
  f : X.PtSimplex n x
  g : X.PtSimplex n x
  i : Fin (n+1)
  t : C → SSet.PtSimplex.RelStruct f g i
abbrev JFNewCat3280QInputOf (C : Type) := JFNewCat3280QData C
open Classical in
noncomputable abbrev JFNewCat3280QLawOf {C : Type} (S : JFNewCat3280QInputOf C) : Prop := ∀ a : C, let t := S.t a; let r := SSet.PtSimplex.RelStruct.mk (f := S.f) (g := S.g) (i := S.i) t.map t.δ_castSucc_map t.δ_succ_map t.δ_map_of_lt t.δ_map_of_gt; SSet.stdSimplex.δ S.i.castSucc ≫ r.map = S.f.map
end PointedSimplexRelationFace
section PointedSimplexProductFace
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3281QData (C : Type) where
  X : SSet.{0}
  n : ℕ
  x : X.obj (op ⟨0⟩)
  f : X.PtSimplex n x
  g : X.PtSimplex n x
  p : X.PtSimplex n x
  i : Fin n
  t : C → SSet.PtSimplex.MulStruct f g p i
abbrev JFNewCat3281QInputOf (C : Type) := JFNewCat3281QData C
open Classical in
noncomputable abbrev JFNewCat3281QLawOf {C : Type} (S : JFNewCat3281QInputOf C) : Prop := ∀ a : C, let t := S.t a; let r := SSet.PtSimplex.MulStruct.mk (f := S.f) (g := S.g) (fg := S.p) (i := S.i) t.map t.δ_castSucc_castSucc_map t.δ_succ_castSucc_map t.δ_succ_succ_map t.δ_map_of_lt t.δ_map_of_gt; SSet.stdSimplex.δ S.i.castSucc.succ ≫ r.map = S.p.map
end PointedSimplexProductFace
section RelativeSimplexExclusion
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3282QData (C : Type) where
  X : SSet.{0}
  A : X.Subcomplex
  t : C → A.N
abbrev JFNewCat3282QInputOf (C : Type) := JFNewCat3282QData C
open Classical in
noncomputable abbrev JFNewCat3282QLawOf {C : Type} (S : JFNewCat3282QInputOf C) : Prop := ∀ i : C, let t := SSet.Subcomplex.N.mk' (A := S.A) (S.t i).toN (S.t i).notMem; t.simplex ∉ S.A.obj (op ⟨t.dim⟩)
end RelativeSimplexExclusion
section RelativeCellExclusion
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3283QData (C : Type) where
  X : SSet.{0}
  Y : SSet.{0}
  i : X ⟶ Y
  d : ℕ
  t : C → SSet.relativeCellComplexOfMono.Cell i d
abbrev JFNewCat3283QInputOf (C : Type) := JFNewCat3283QData C
open Classical in
noncomputable abbrev JFNewCat3283QLawOf {C : Type} (S : JFNewCat3283QInputOf C) : Prop := ∀ a : C, let t := SSet.relativeCellComplexOfMono.Cell.mk (i := S.i) (d := S.d) (S.t a).simplex (S.t a).nonDegenerate (S.t a).notMem; t.simplex ∉ Set.range (S.i.app (op ⟨S.d⟩))
end RelativeCellExclusion
section PairingRankRestriction
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3284QData (C : Type) where
  [o : PartialOrder C]
  X : SSet.{0}
  A : X.Subcomplex
  P : A.Pairing
  t : P.RankFunction C
abbrev JFNewCat3284QInputOf (C : Type) := JFNewCat3284QData C
open Classical in
noncomputable abbrev JFNewCat3284QLawOf {C : Type} (S : JFNewCat3284QInputOf C) : Prop := letI := S.o; let p := SSet.Subcomplex.Pairing.mk (A := S.A) S.P.I S.P.II S.P.inter S.P.union S.P.p; let t := SSet.Subcomplex.Pairing.RankFunction.mk (P := p) S.t.rank S.t.lt; let w := SSet.Subcomplex.Pairing.WeakRankFunction.mk (P := p) t.rank (fun h _ => t.lt h); ∀ x y : p.II, p.AncestralRel x y → x.val.dim = y.val.dim → w.rank x < w.rank y
end PairingRankRestriction
section PairingCellRank
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3285QData (C : Type) where
  [o : LinearOrder C]
  X : SSet.{0}
  A : X.Subcomplex
  P : A.Pairing
  t : P.RankFunction C
  i : C
  c : t.Cell i
abbrev JFNewCat3285QInputOf (C : Type) := JFNewCat3285QData C
open Classical in
noncomputable abbrev JFNewCat3285QLawOf {C : Type} (S : JFNewCat3285QInputOf C) : Prop := letI := S.o; let c := SSet.Subcomplex.Pairing.RankFunction.Cell.mk (f := S.t) (i := S.i) S.c.s S.c.rank_s; S.t.rank c.s = S.i
end PairingCellRank
section PairingCoreRank
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3286QData (C : Type) where
  [o : PartialOrder C]
  X : SSet.{0}
  A : X.Subcomplex
  P : SSet.Subcomplex.PairingCore.{0} A
  t : P.RankFunction C
abbrev JFNewCat3286QInputOf (C : Type) := JFNewCat3286QData C
open Classical in
noncomputable abbrev JFNewCat3286QLawOf {C : Type} (S : JFNewCat3286QInputOf C) : Prop := letI := S.o; let f := SSet.Subcomplex.PairingCore.RankFunction.mk (h := S.P) S.t.rank S.t.lt; ∀ x y : S.P.ι, S.P.AncestralRel x y → f.rank x < f.rank y
end PairingCoreRank
section FilteredMapStage
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3287QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  A : FilteredObject C D
  B : FilteredObject C D
  t : FilteredObject.Hom A B
  i : D
abbrev JFNewCat3287QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3287QData C
open Classical in
noncomputable abbrev JFNewCat3287QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3287QInputOf C) : (letI := S.d; S.A.filtration.diagram.obj S.i ⟶ S.B.X) := letI := S.d; let f := Filtration.mk (X := S.A.X) S.A.filtration.toMonoOver; let A := FilteredObject.mk S.A.X f; let t := FilteredObject.Hom.mk (F := A) (G := S.B) S.t.hom S.t.natTrans S.t.comm; t.natTrans.app S.i ≫ S.B.filtration.ι.app S.i
open Classical in
noncomputable abbrev JFNewCat3287QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3287QInputOf C) : (letI := S.d; S.A.filtration.diagram.obj S.i ⟶ S.B.X) := letI := S.d; S.A.filtration.ι.app S.i ≫ S.t.hom
end FilteredMapStage
section DinaturalHexagon
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3288QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : Dᵒᵖ ⥤ D ⥤ C
  G : Dᵒᵖ ⥤ D ⥤ C
  t : DinatTrans F G
  X : D
  Y : D
  f : X ⟶ Y
abbrev JFNewCat3288QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3288QData C
open Classical in
noncomputable abbrev JFNewCat3288QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3288QInputOf C) : (letI := S.d; (S.F.obj (op S.Y)).obj S.X ⟶ (S.G.obj (op S.X)).obj S.Y) := letI := S.d; let t := DinatTrans.mk (F := S.F) (G := S.G) S.t.app S.t.dinaturality; (S.F.map S.f.op).app S.X ≫ t.app S.X ≫ (S.G.obj (op S.X)).map S.f
open Classical in
noncomputable abbrev JFNewCat3288QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3288QInputOf C) : (letI := S.d; (S.F.obj (op S.Y)).obj S.X ⟶ (S.G.obj (op S.X)).obj S.Y) := letI := S.d; (S.F.obj (op S.Y)).map S.f ≫ S.t.app S.Y ≫ (S.G.map S.f.op).app S.Y
end DinaturalHexagon
section ProfunctorComparisonSquare
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3289QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  P : ProfunctorCore.{0} C D
  Q : ProfunctorCore.{0} C D
  t : ProfunctorCore.Hom P Q
  X : C
  Y : C
  U : D
  V : D
  f : X ⟶ Y
  g : U ⟶ V
abbrev JFNewCat3289QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3289QData C
open Classical in
noncomputable abbrev JFNewCat3289QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3289QInputOf C) : Prop := letI := S.d; let P := ProfunctorCore.mk (C := C) (D := S.D) S.P.obj S.P.map S.P.map_id S.P.map_comp; let t := ProfunctorCore.Hom.mk (P := P) (Q := S.Q) S.t.app S.t.naturality; P.map S.f S.g ≫ t.app S.Y S.U = t.app S.X S.V ≫ S.Q.map S.f S.g
end ProfunctorComparisonSquare
section BasedTransformationNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3290QData (C : Type) [Leanify.Types.SmallCategory C] where
  A : BasedCategory.{0,0} C
  B : BasedCategory.{0,0} C
  F : BasedFunctor A B
  G : BasedFunctor A B
  t : BasedNatTrans F G
  X : A.obj
  Y : A.obj
  f : X ⟶ Y
abbrev JFNewCat3290QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3290QData C
open Classical in
noncomputable abbrev JFNewCat3290QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3290QInputOf C) : Prop := let A := BasedCategory.mk S.A.obj S.A.category S.A.p; let F := BasedFunctor.mk (𝒳 := A) (𝒴 := S.B) S.F.toFunctor S.F.w; let t := BasedNatTrans.mk (F := F) (G := S.G) S.t.toNatTrans S.t.isHomLift'; F.toFunctor.map S.f ≫ t.toNatTrans.app S.Y = t.toNatTrans.app S.X ≫ S.G.toFunctor.map S.f
end BasedTransformationNaturality
section SetColimitLegDescent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3291QData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  A : Functor.CoconeTypes.{0} F
  B : Functor.CoconeTypes.{0} F
  t : Functor.CoconeTypes.IsColimitCore.{0} A
  j : C
abbrev JFNewCat3291QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3291QData C
open Classical in
noncomputable abbrev JFNewCat3291QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3291QInputOf C) : Prop := let a := Functor.CoconeTypes.mk (F := S.F) S.A.pt S.A.ι S.A.ι_naturality; let t := Functor.CoconeTypes.IsColimitCore.mk (c := a) S.t.desc S.t.fac S.t.funext; t.desc S.B ∘ a.ι S.j = S.B.ι S.j
end SetColimitLegDescent
section TriangleMapFirstSquare
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3292QData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : HasShift C ℤ]
  A : Pretriangulated.Triangle C
  B : Pretriangulated.Triangle C
  t : Pretriangulated.TriangleMorphism A B
abbrev JFNewCat3292QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3292QData C
open Classical in
noncomputable abbrev JFNewCat3292QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3292QInputOf C) : (letI := S.h; S.A.obj₁ ⟶ S.B.obj₂) := letI := S.h; let A := Pretriangulated.Triangle.mk' S.A.obj₁ S.A.obj₂ S.A.obj₃ S.A.mor₁ S.A.mor₂ S.A.mor₃; let t := Pretriangulated.TriangleMorphism.mk (T₁ := A) (T₂ := S.B) S.t.hom₁ S.t.hom₂ S.t.hom₃ S.t.comm₁ S.t.comm₂ S.t.comm₃; A.mor₁ ≫ t.hom₂
open Classical in
noncomputable abbrev JFNewCat3292QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3292QInputOf C) : (letI := S.h; S.A.obj₁ ⟶ S.B.obj₂) := letI := S.h; S.t.hom₁ ≫ S.B.mor₁
end TriangleMapFirstSquare
section ProjectiveResolutionMapComponent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3293QData (C : Type) [Leanify.Types.SmallCategory C] where
  [o : HasZeroObject C]
  [h : HasZeroMorphisms C]
  X : C
  Y : C
  f : X ⟶ Y
  A : ProjectiveResolution X
  B : ProjectiveResolution Y
  t : ProjectiveResolution.Hom A B f
abbrev JFNewCat3293QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3293QData C
open Classical in
noncomputable abbrev JFNewCat3293QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3293QInputOf C) : (letI := S.o; letI := S.h; S.A.complex.X 0 ⟶ S.Y) := letI := S.o; letI := S.h; let A := ProjectiveResolution.mk (Z := S.X) (hasHomology := S.A.hasHomology) S.A.complex S.A.projective S.A.π S.A.quasiIso; let t := ProjectiveResolution.Hom.mk (P := A) (P' := S.B) (f := S.f) S.t.hom S.t.hom_f_zero_comp_π_f_zero; t.hom.f 0 ≫ S.B.π.f 0
open Classical in
noncomputable abbrev JFNewCat3293QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3293QInputOf C) : (letI := S.o; letI := S.h; S.A.complex.X 0 ⟶ S.Y) := letI := S.o; letI := S.h; S.A.π.f 0 ≫ ((ChainComplex.single₀ C).map S.f).f 0
end ProjectiveResolutionMapComponent
section InjectiveResolutionMapComponent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3294QData (C : Type) [Leanify.Types.SmallCategory C] where
  [o : HasZeroObject C]
  [h : HasZeroMorphisms C]
  X : C
  Y : C
  f : X ⟶ Y
  A : InjectiveResolution X
  B : InjectiveResolution Y
  t : InjectiveResolution.Hom A B f
abbrev JFNewCat3294QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3294QData C
open Classical in
noncomputable abbrev JFNewCat3294QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3294QInputOf C) : (letI := S.o; letI := S.h; S.X ⟶ S.B.cocomplex.X 0) := letI := S.o; letI := S.h; let A := InjectiveResolution.mk (Z := S.X) (hasHomology := S.A.hasHomology) S.A.cocomplex S.A.injective S.A.ι S.A.quasiIso; let t := InjectiveResolution.Hom.mk (I := A) (I' := S.B) (f := S.f) S.t.hom S.t.ι_f_zero_comp_hom_f_zero; A.ι.f 0 ≫ t.hom.f 0
open Classical in
noncomputable abbrev JFNewCat3294QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3294QInputOf C) : (letI := S.o; letI := S.h; S.X ⟶ S.B.cocomplex.X 0) := letI := S.o; letI := S.h; ((CochainComplex.single₀ C).map S.f).f 0 ≫ S.B.ι.f 0
end InjectiveResolutionMapComponent
section SymmetricBraidingCancellation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3295QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [b : SymmetricCategory C]
  X : C
  Y : C
abbrev JFNewCat3295QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3295QData C
open Classical in
noncomputable abbrev JFNewCat3295QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3295QInputOf C) : (letI := S.m; MonoidalCategoryStruct.tensorObj S.X S.Y ⟶ MonoidalCategoryStruct.tensorObj S.X S.Y) := letI := S.m; let b := BraidedCategory.mk (C := C) S.b.braiding S.b.braiding_naturality_right S.b.braiding_naturality_left S.b.hexagon_forward S.b.hexagon_reverse; let s := SymmetricCategory.mk (toBraidedCategory := b) S.b.symmetry; (s.braiding S.X S.Y).hom ≫ (s.braiding S.Y S.X).hom
open Classical in
noncomputable abbrev JFNewCat3295QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3295QInputOf C) : (letI := S.m; MonoidalCategoryStruct.tensorObj S.X S.Y ⟶ MonoidalCategoryStruct.tensorObj S.X S.Y) := 𝟙 _
end SymmetricBraidingCancellation
section TensorArrowFactorization
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3296QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  X : C
  Y : C
  U : C
  V : C
  f : X ⟶ Y
  g : U ⟶ V
abbrev JFNewCat3296QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3296QData C
open Classical in
noncomputable abbrev JFNewCat3296QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3296QInputOf C) : (letI := S.m; MonoidalCategoryStruct.tensorObj S.X S.U ⟶ MonoidalCategoryStruct.tensorObj S.Y S.V) := let c := MonoidalCategoryStruct.mk (C := C) S.m.tensorObj S.m.whiskerLeft S.m.whiskerRight S.m.tensorHom S.m.tensorUnit S.m.associator S.m.leftUnitor S.m.rightUnitor; let m := MonoidalCategory.mk (toMonoidalCategoryStruct := c) S.m.tensorHom_def S.m.id_tensorHom_id S.m.tensorHom_comp_tensorHom S.m.whiskerLeft_id S.m.id_whiskerRight S.m.associator_naturality S.m.leftUnitor_naturality S.m.rightUnitor_naturality S.m.pentagon S.m.triangle; m.tensorHom S.f S.g
open Classical in
noncomputable abbrev JFNewCat3296QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3296QInputOf C) : (letI := S.m; MonoidalCategoryStruct.tensorObj S.X S.U ⟶ MonoidalCategoryStruct.tensorObj S.Y S.V) := letI := S.m; MonoidalCategoryStruct.whiskerRight S.f S.U ≫ MonoidalCategoryStruct.whiskerLeft S.Y S.g
end TensorArrowFactorization
section LaxTensorNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3297QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [e : MonoidalCategory D]
  F : LaxMonoidalFunctor C D
  G : LaxMonoidalFunctor C D
  t : LaxMonoidalFunctor.Hom F G
  X : C
  Y : C
  u : X ⟶ Y
abbrev JFNewCat3297QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3297QData C
open Classical in
noncomputable abbrev JFNewCat3297QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3297QInputOf C) : Prop := letI := S.m; letI := S.d; letI := S.e; let F := LaxMonoidalFunctor.mk S.F.toFunctor S.F.laxMonoidal; let t := LaxMonoidalFunctor.Hom.mk (F := F) (G := S.G) S.t.hom S.t.isMonoidal; F.toFunctor.map S.u ≫ t.hom.app S.Y = t.hom.app S.X ≫ S.G.toFunctor.map S.u
end LaxTensorNaturality
section MonoidalUnitCancellation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3298QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [e : MonoidalCategory D]
  F : C ⥤ D
  [t : F.Monoidal]
abbrev JFNewCat3298QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3298QData C
open Classical in
noncomputable abbrev JFNewCat3298QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3298QInputOf C) : Prop := letI := S.m; letI := S.d; letI := S.e; let l := Functor.LaxMonoidal.mk (F := S.F) S.t.ε S.t.μ S.t.μ_natural_left S.t.μ_natural_right S.t.associativity S.t.left_unitality S.t.right_unitality; let o := Functor.OplaxMonoidal.mk (F := S.F) S.t.η S.t.δ S.t.δ_natural_left S.t.δ_natural_right S.t.oplax_associativity S.t.oplax_left_unitality S.t.oplax_right_unitality; let t := Functor.Monoidal.mk (F := S.F) (toLaxMonoidal := l) (toOplaxMonoidal := o) S.t.ε_η S.t.η_ε S.t.μ_δ S.t.δ_μ; t.ε ≫ t.η = 𝟙 _
end MonoidalUnitCancellation

section
structure JBFredholmSplittingOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : E →L[ℝ] E
  d : ContinuousLinearMap.FredholmPackage f
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBFredholmSplittingPointOf (z : JBFredholmSplittingOf E) : E :=
  z.x
noncomputable abbrev JBFredholmSplittingTest0Of (z : JBFredholmSplittingOf E) : Prop :=
  z.x ∈ (FredholmDecomposition.mk z.d.decDom.X₀ z.d.decDom.X₁ z.d.decDom.isTopCompl z.d.decDom.finite_X₀).X₀ ↔ z.f z.x = 0
noncomputable abbrev JBFredholmSplittingTest1Of (z : JBFredholmSplittingOf E) : Prop :=
  z.f.range = (ContinuousLinearMap.FredholmPackage.mk (u := z.f) (FredholmDecomposition.mk z.d.decDom.X₀ z.d.decDom.X₁ z.d.decDom.isTopCompl z.d.decDom.finite_X₀) z.d.decCodom z.d.equiv z.d.eq_equiv).decCodom.X₁
end
section
structure JBRightInverseBoundOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : E →L[ℝ] E
  g : ContinuousLinearMap.NonlinearRightInverse f
  b : LocallyBoundedMap E E
  x : E
  h : b x = g x
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBRightInverseBoundFirstOf (z : JBRightInverseBoundOf E) : E :=
  ContinuousLinearMap.NonlinearRightInverse.mk (f := z.f) z.g z.g.nnnorm z.g.bound' z.g.right_inv' z.x
noncomputable abbrev JBRightInverseBoundSecondOf (z : JBRightInverseBoundOf E) : E :=
  z.g z.x
noncomputable abbrev JBRightInverseBoundTest0Of (z : JBRightInverseBoundOf E) : Prop :=
  z.f (LocallyBoundedMap.mk z.b z.b.comap_cobounded_le' z.x) = z.x
end
section
structure JBTaggedBoxSumOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : BoxIntegral.Box (Fin 2)
  p : BoxIntegral.TaggedPrepartition I
  h : p.toPrepartition.IsPartition
  f : BoxIntegral.BoxAdditiveMap (Fin 2) E ⊤
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBTaggedBoxSumPointOf (z : JBTaggedBoxSumOf E) : E :=
  z.x
noncomputable abbrev JBTaggedBoxSumTest0Of (z : JBTaggedBoxSumOf E) : Prop :=
  ∀ J, (BoxIntegral.TaggedPrepartition.mk (BoxIntegral.Prepartition.mk (I := z.I) z.p.boxes z.p.le_of_mem' z.p.pairwiseDisjoint) z.p.tag z.p.tag_mem_Icc).tag J ∈ BoxIntegral.Box.Icc z.I
noncomputable abbrev JBTaggedBoxSumTest1Of (z : JBTaggedBoxSumOf E) : Prop :=
  (∑ J ∈ (BoxIntegral.Prepartition.mk (I := z.I) z.p.boxes z.p.le_of_mem' z.p.pairwiseDisjoint).boxes, BoxIntegral.BoxAdditiveMap.mk (I := (⊤ : WithTop (BoxIntegral.Box (Fin 2)))) z.f z.f.sum_partition_boxes' J) = z.f z.I
end
section BifunctorPullbackLeg
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3299QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  U : Type
  [u : Leanify.Types.SmallCategory U]
  X : D
  Y : D
  f : X ⟶ Y
  A : U
  B : U
  g : A ⟶ B
  F : Dᵒᵖ ⥤ U ⥤ C
  t : F.PullbackObjObj f g
abbrev JFNewCat3299QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3299QData C
open Classical in
noncomputable abbrev JFNewCat3299QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3299QInputOf C) : (letI := S.d; letI := S.u; (S.F.obj (op S.Y)).obj S.A ⟶ (S.F.obj (op S.X)).obj S.A) := letI := S.d; letI := S.u; let t := Functor.PullbackObjObj.mk (G := S.F) (f₁ := S.f) (f₃ := S.g) S.t.pt S.t.fst S.t.snd S.t.isPullback S.t.π S.t.π_fst S.t.π_snd; t.π ≫ t.fst
open Classical in
noncomputable abbrev JFNewCat3299QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3299QInputOf C) : (letI := S.d; letI := S.u; (S.F.obj (op S.Y)).obj S.A ⟶ (S.F.obj (op S.X)).obj S.A) := letI := S.d; letI := S.u; (S.F.map S.f.op).app S.A
end BifunctorPullbackLeg
section BifunctorPushoutLeg
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3300QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  U : Type
  [u : Leanify.Types.SmallCategory U]
  X : D
  Y : D
  f : X ⟶ Y
  A : U
  B : U
  g : A ⟶ B
  F : D ⥤ U ⥤ C
  t : F.PushoutObjObj f g
abbrev JFNewCat3300QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3300QData C
open Classical in
noncomputable abbrev JFNewCat3300QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3300QInputOf C) : (letI := S.d; letI := S.u; (S.F.obj S.Y).obj S.A ⟶ (S.F.obj S.Y).obj S.B) := letI := S.d; letI := S.u; let t := Functor.PushoutObjObj.mk (F := S.F) (f₁ := S.f) (f₂ := S.g) S.t.pt S.t.inl S.t.inr S.t.isPushout S.t.ι S.t.inl_ι S.t.inr_ι; t.inl ≫ t.ι
open Classical in
noncomputable abbrev JFNewCat3300QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3300QInputOf C) : (letI := S.d; letI := S.u; (S.F.obj S.Y).obj S.A ⟶ (S.F.obj S.Y).obj S.B) := letI := S.d; letI := S.u; (S.F.obj S.Y).map S.g
end BifunctorPushoutLeg
section ParametricAdjointTranspose
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3301QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  U : Type
  [u : Leanify.Types.SmallCategory U]
  F : D ⥤ U ⥤ C
  G : Dᵒᵖ ⥤ C ⥤ U
  t : ParametrizedAdjunction F G
  X : D
  A : U
  Y : C
  f : (F.obj X).obj A ⟶ Y
abbrev JFNewCat3301QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3301QData C
open Classical in
noncomputable abbrev JFNewCat3301QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3301QInputOf C) : (letI := S.d; letI := S.u; (S.F.obj S.X).obj S.A ⟶ S.Y) := letI := S.d; letI := S.u; let t := ParametrizedAdjunction.mk (F := S.F) (G := S.G) S.t.adj S.t.unit_whiskerRight_map; let e := (t.adj S.X).homEquiv S.A S.Y; e.symm (e S.f)
open Classical in
noncomputable abbrev JFNewCat3301QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3301QInputOf C) : (letI := S.d; letI := S.u; (S.F.obj S.X).obj S.A ⟶ S.Y) := S.f
end ParametricAdjointTranspose
section ShiftedTransformationSquare
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3302QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [s : HasShift C ℤ]
  F : SingleFunctors D C ℤ
  G : SingleFunctors D C ℤ
  t : SingleFunctors.Hom F G
  n : ℤ
  X : D
  Y : D
  f : X ⟶ Y
abbrev JFNewCat3302QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3302QData C
open Classical in
noncomputable abbrev JFNewCat3302QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3302QInputOf C) : (letI := S.d; letI := S.s; (S.F.functor S.n).obj S.X ⟶ (S.G.functor S.n).obj S.Y) := letI := S.d; letI := S.s; let F := SingleFunctors.mk (C := S.D) (D := C) (A := ℤ) S.F.functor S.F.shiftIso S.F.shiftIso_zero S.F.shiftIso_add; let t := SingleFunctors.Hom.mk (F := F) (G := S.G) S.t.hom S.t.comm; (F.functor S.n).map S.f ≫ (t.hom S.n).app S.Y
open Classical in
noncomputable abbrev JFNewCat3302QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3302QInputOf C) : (letI := S.d; letI := S.s; (S.F.functor S.n).obj S.X ⟶ (S.G.functor S.n).obj S.Y) := letI := S.d; letI := S.s; (S.t.hom S.n).app S.X ≫ (S.G.functor S.n).map S.f
end ShiftedTransformationSquare
section ShiftComparisonCancellation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3303QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [s : HasShift C ℤ]
  [h : HasShift D ℤ]
  F : D ⥤ C
  t : F.CommShift ℤ
  X : D
  n : ℤ
abbrev JFNewCat3303QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3303QData C
open Classical in
noncomputable abbrev JFNewCat3303QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3303QInputOf C) : (letI := S.d; letI := S.s; letI := S.h; S.F.obj ((shiftFunctor S.D S.n).obj S.X) ⟶ S.F.obj ((shiftFunctor S.D S.n).obj S.X)) := letI := S.d; letI := S.s; letI := S.h; let t := Functor.CommShift.mk (F := S.F) (A := ℤ) S.t.commShiftIso S.t.commShiftIso_zero S.t.commShiftIso_add; let e := (t.commShiftIso S.n).app S.X; e.hom ≫ e.inv
open Classical in
noncomputable abbrev JFNewCat3303QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3303QInputOf C) : (letI := S.d; letI := S.s; letI := S.h; S.F.obj ((shiftFunctor S.D S.n).obj S.X) ⟶ S.F.obj ((shiftFunctor S.D S.n).obj S.X)) := 𝟙 _
end ShiftComparisonCancellation
section ShiftAdditionCancellation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3304QData (C : Type) [Leanify.Types.SmallCategory C] where
  t : ShiftMkCore C ℤ
  X : C
  n : ℤ
  m : ℤ
abbrev JFNewCat3304QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3304QData C
open Classical in
noncomputable abbrev JFNewCat3304QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3304QInputOf C) : (S.t.F (S.n + S.m)).obj S.X ⟶ (S.t.F (S.n + S.m)).obj S.X := let t := ShiftMkCore.mk (C := C) (A := ℤ) S.t.F S.t.zero S.t.add S.t.assoc_hom_app S.t.zero_add_hom_app S.t.add_zero_hom_app; let e := (t.add S.n S.m).app S.X; e.hom ≫ e.inv
open Classical in
noncomputable abbrev JFNewCat3304QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3304QInputOf C) : (S.t.F (S.n + S.m)).obj S.X ⟶ (S.t.F (S.n + S.m)).obj S.X := 𝟙 _
end ShiftAdditionCancellation
section ShiftMapComposite
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3305QData (C : Type) [Leanify.Types.SmallCategory C] where
  [s : HasShift C ℤ]
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
  n : ℤ
abbrev JFNewCat3305QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3305QData C
open Classical in
noncomputable abbrev JFNewCat3305QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3305QInputOf C) : (letI := S.s; (shiftFunctor C S.n).obj S.X ⟶ (shiftFunctor C S.n).obj S.Z) := letI := HasShift.mk (C := C) (A := ℤ) S.s.shift S.s.shiftMonoidal; (shiftFunctor C S.n).map (S.f ≫ S.g)
open Classical in
noncomputable abbrev JFNewCat3305QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3305QInputOf C) : (letI := S.s; (shiftFunctor C S.n).obj S.X ⟶ (shiftFunctor C S.n).obj S.Z) := letI := S.s; (shiftFunctor C S.n).map S.f ≫ (shiftFunctor C S.n).map S.g
end ShiftMapComposite

section
structure JBContentExhaustionOf (E : Type) [TopologicalSpace E] where
  k : CompactExhaustion E
  c : MeasureTheory.Content E
  n : ℕ
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBContentExhaustionPointOf (z : JBContentExhaustionOf E) : E :=
  z.x
noncomputable abbrev JBContentExhaustionTest0Of (z : JBContentExhaustionOf E) : Prop :=
  ∃ i, z.x ∈ CompactExhaustion.mk z.k.toFun z.k.isCompact' z.k.subset_interior_succ' z.k.iUnion_eq' i
noncomputable abbrev JBContentExhaustionTest1Of (z : JBContentExhaustionOf E) : Prop :=
  (MeasureTheory.Content.mk z.c.toFun z.c.mono' z.c.sup_disjoint' z.c.sup_le').toFun ⟨z.k.toFun z.n,z.k.isCompact' _⟩ ≤ (MeasureTheory.Content.mk z.c.toFun z.c.mono' z.c.sup_disjoint' z.c.sup_le').toFun ⟨z.k.toFun (z.n+1),z.k.isCompact' _⟩
end
section
structure JBSpanningContentOf (E : Type) [MeasurableSpace E] where
  μ : MeasureTheory.Measure E
  C : Set (Set E)
  s : MeasureTheory.Measure.FiniteSpanningSetsIn μ C
  c : MeasureTheory.AddContent ℝ C
  n : ℕ
  x : E
variable {E : Type} [MeasurableSpace E]
noncomputable abbrev JBSpanningContentPointOf (z : JBSpanningContentOf E) : E :=
  z.x
noncomputable abbrev JBSpanningContentTest0Of (z : JBSpanningContentOf E) : Prop :=
  z.μ ((MeasureTheory.Measure.FiniteSpanningSetsIn.mk (μ := z.μ) (C := z.C) z.s.set z.s.set_mem z.s.finite z.s.spanning).set z.n) < ⊤
noncomputable abbrev JBSpanningContentTest1Of (z : JBSpanningContentOf E) : Prop :=
  MeasureTheory.AddContent.mk (C := z.C) z.c z.c.empty' z.c.sUnion' ∅ = 0
end
section
structure JBBundleFiberChartOf (E : Type) [TopologicalSpace E] where
  f : E → E
  t : Bundle.Trivialization E f
  x : E
  h : x ∈ t.source
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBBundleFiberChartFirstOf (z : JBBundleFiberChartOf E) : E :=
  (Bundle.Trivialization.mk (proj := z.f) z.t.toOpenPartialHomeomorph z.t.baseSet z.t.open_baseSet z.t.source_eq z.t.target_eq z.t.proj_toFun z.x).2
noncomputable abbrev JBBundleFiberChartSecondOf (z : JBBundleFiberChartOf E) : E :=
  (Bundle.Pretrivialization.mk (proj := z.f) z.t.toOpenPartialHomeomorph.toPartialEquiv z.t.open_target z.t.baseSet z.t.open_baseSet z.t.source_eq z.t.target_eq z.t.proj_toFun z.x).2
noncomputable abbrev JBBundleFiberChartTest0Of (z : JBBundleFiberChartOf E) : Prop :=
  (Bundle.Trivialization.mk (proj := z.f) z.t.toOpenPartialHomeomorph z.t.baseSet z.t.open_baseSet z.t.source_eq z.t.target_eq z.t.proj_toFun z.x).1 = z.f z.x
end
section
structure JBHomotopyInversePointOf (E : Type) [TopologicalSpace E] where
  e : ContinuousMap.HomotopyEquiv E E
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBHomotopyInversePointFirstOf (z : JBHomotopyInversePointOf E) : E :=
  (ContinuousMap.HomotopyEquiv.mk z.e.toFun z.e.invFun z.e.left_inv z.e.right_inv).symm z.x
noncomputable abbrev JBHomotopyInversePointSecondOf (z : JBHomotopyInversePointOf E) : E :=
  z.e.invFun z.x
noncomputable abbrev JBHomotopyInversePointTest0Of (z : JBHomotopyInversePointOf E) : Prop :=
  ((ContinuousMap.HomotopyEquiv.mk z.e.toFun z.e.invFun z.e.left_inv z.e.right_inv).toFun.comp z.e.invFun).Homotopic (ContinuousMap.id E)
end
section
structure JBAssembledDistancesOf (E : Type) [MetricSpace E] where
  x : E
  y : E
variable {E : Type} [MetricSpace E]
noncomputable abbrev JBAssembledDistancesPointOf (z : JBAssembledDistancesOf E) : E :=
  z.x
noncomputable abbrev JBAssembledDistancesTest0Of (z : JBAssembledDistancesOf E) : Prop :=
  @dist E (PseudoMetricSpace.mk (α := E) dist_self dist_comm dist_triangle edist edist_dist inferInstance PseudoMetricSpace.uniformity_dist (Bornology.mk (Bornology.cobounded E) (Bornology.le_cofinite E)) PseudoMetricSpace.cobounded_sets).toDist z.x z.y = PseudoMetric.mk (dist : E → E → ℝ) dist_self dist_comm dist_triangle z.y z.x
noncomputable abbrev JBAssembledDistancesTest1Of (z : JBAssembledDistancesOf E) : Prop :=
  @edist E (@EMetricSpace.mk E (PseudoEMetricSpace.mk edist_self edist_comm edist_triangle inferInstance PseudoEMetricSpace.uniformity_edist) EMetricSpace.eq_of_edist_eq_zero).toPseudoEMetricSpace.toEDist z.x z.y = 0 → z.x = z.y
end
section
structure JBMetricUniformityOf (E : Type) [MetricSpace E] where
  x : E
  y : E
variable {E : Type} [MetricSpace E]
noncomputable abbrev JBMetricUniformityPointOf (z : JBMetricUniformityOf E) : E :=
  z.x
noncomputable abbrev JBMetricUniformityTest0Of (z : JBMetricUniformityOf E) : Prop :=
  @dist E (Dist.mk dist) z.x z.y = dist z.y z.x
noncomputable abbrev JBMetricUniformityTest1Of (z : JBMetricUniformityOf E) : Prop :=
  ∀ s ∈ (UniformSpace.Core.mk (uniformity E) (inferInstance : UniformSpace E).toCore.refl (inferInstance : UniformSpace E).toCore.symm (inferInstance : UniformSpace E).toCore.comp).uniformity, (z.x,z.x) ∈ s
end
section
structure JBEsakiaObservationOf (E : Type) [TopologicalSpace E] where
  f : EsakiaHom ℝ ℝ
  r : ℝ
  g : ContinuousMap ℝ E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBEsakiaObservationFirstOf (z : JBEsakiaObservationOf E) : E :=
  z.g (EsakiaHom.mk (ContinuousOrderHom.mk z.f.toOrderHom z.f.continuous_toFun) z.f.exists_map_eq_of_map_le' z.r)
noncomputable abbrev JBEsakiaObservationSecondOf (z : JBEsakiaObservationOf E) : E :=
  z.g (PseudoEpimorphism.mk z.f.toOrderHom z.f.exists_map_eq_of_map_le' z.r)
noncomputable abbrev JBEsakiaObservationTest0Of (z : JBEsakiaObservationOf E) : Prop :=
  ∀ b, z.f z.r ≤ b → ∃ a, z.r ≤ a ∧ EsakiaHom.mk (ContinuousOrderHom.mk z.f.toOrderHom z.f.continuous_toFun) z.f.exists_map_eq_of_map_le' a = b
end
section
structure JBBasisRepresentationsOf (E : Type) [TopologicalSpace E] where
  b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))
  h : HilbertBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))
  v : EuclideanSpace ℝ (Fin 2)
  g : ContinuousMap (EuclideanSpace ℝ (Fin 2)) E
  i : Fin 2
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBBasisRepresentationsFirstOf (z : JBBasisRepresentationsOf E) : E :=
  z.g ((OrthonormalBasis.ofRepr z.b.repr) z.i)
noncomputable abbrev JBBasisRepresentationsSecondOf (z : JBBasisRepresentationsOf E) : E :=
  z.g (z.b z.i)
noncomputable abbrev JBBasisRepresentationsTest0Of (z : JBBasisRepresentationsOf E) : Prop :=
  (HilbertBasis.ofRepr z.h.repr).repr.symm ((HilbertBasis.ofRepr z.h.repr).repr z.v) = z.v
end
section
structure JBDefinitePairingOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  p : InnerProductSpace.Core ℝ E
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBDefinitePairingPointOf (z : JBDefinitePairingOf E) : E :=
  z.x
noncomputable abbrev JBDefinitePairingTest0Of (z : JBDefinitePairingOf E) : Prop :=
  0 ≤ @Inner.inner ℝ E (PreInnerProductSpace.Core.mk z.p.toInner z.p.conj_inner_symm z.p.re_inner_nonneg z.p.add_left z.p.smul_left).toInner z.x z.x
noncomputable abbrev JBDefinitePairingTest1Of (z : JBDefinitePairingOf E) : Prop :=
  @Inner.inner ℝ E (InnerProductSpace.Core.mk (PreInnerProductSpace.Core.mk z.p.toInner z.p.conj_inner_symm z.p.re_inner_nonneg z.p.add_left z.p.smul_left) z.p.definite).toCore.toInner z.x z.x = 0 → z.x = 0
end
section
structure JBCompatiblePairingOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  p : InnerProductSpace ℝ E
  x : E
  y : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBCompatiblePairingPointOf (z : JBCompatiblePairingOf E) : E :=
  z.x
noncomputable abbrev JBCompatiblePairingTest0Of (z : JBCompatiblePairingOf E) : Prop :=
  ‖z.x‖ ^ 2 = @Inner.inner ℝ E (@InnerProductSpace.mk ℝ E _ _ z.p.toNormedSpace (Inner.mk (@Inner.inner ℝ E z.p.toInner)) z.p.norm_sq_eq_re_inner z.p.conj_inner_symm z.p.add_left z.p.smul_left).toInner z.x z.x
noncomputable abbrev JBCompatiblePairingTest1Of (z : JBCompatiblePairingOf E) : Prop :=
  @Inner.inner ℝ E (@InnerProductSpace.mk ℝ E _ _ z.p.toNormedSpace (Inner.mk (@Inner.inner ℝ E z.p.toInner)) z.p.norm_sq_eq_re_inner z.p.conj_inner_symm z.p.add_left z.p.smul_left).toInner (z.x + z.y) z.x = (@Inner.inner ℝ E z.p.toInner) z.x z.x + (@Inner.inner ℝ E z.p.toInner) z.y z.x
end
section
structure JBModelDiffeomorphismOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : ModelWithCorners ℝ E E
  e : Diffeomorph I I E E 1
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBModelDiffeomorphismFirstOf (z : JBModelDiffeomorphismOf E) : E :=
  Diffeomorph.mk (I := (ModelWithCorners.mk (𝕜 := ℝ) z.I.toPartialEquiv z.I.source_eq z.I.convex_range' z.I.nonempty_interior' z.I.continuous_toFun z.I.continuous_invFun)) (I' := z.I) z.e.toEquiv z.e.contMDiff_toFun z.e.contMDiff_invFun z.x
noncomputable abbrev JBModelDiffeomorphismSecondOf (z : JBModelDiffeomorphismOf E) : E :=
  PartialDiffeomorph.mk (I := z.I) (J := z.I) z.e.toPartialDiffeomorph.toPartialEquiv z.e.toPartialDiffeomorph.open_source z.e.toPartialDiffeomorph.open_target z.e.toPartialDiffeomorph.contMDiffOn_toFun z.e.toPartialDiffeomorph.contMDiffOn_invFun z.x
noncomputable abbrev JBModelDiffeomorphismTest0Of (z : JBModelDiffeomorphismOf E) : Prop :=
  (Diffeomorph.mk (I := (ModelWithCorners.mk (𝕜 := ℝ) z.I.toPartialEquiv z.I.source_eq z.I.convex_range' z.I.nonempty_interior' z.I.continuous_toFun z.I.continuous_invFun)) (I' := z.I) z.e.toEquiv z.e.contMDiff_toFun z.e.contMDiff_invFun).symm (z.e z.x) = z.x
end
section
structure JBChartMembershipOf (E : Type) [TopologicalSpace E] where
  c : ChartedSpaceCore E E
  d : ChartedSpace E E
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBChartMembershipPointOf (z : JBChartMembershipOf E) : E :=
  z.x
noncomputable abbrev JBChartMembershipTest0Of (z : JBChartMembershipOf E) : Prop :=
  z.x ∈ ((ChartedSpaceCore.mk z.c.atlas z.c.chartAt z.c.mem_chart_source z.c.chart_mem_atlas z.c.open_source z.c.continuousOn_toFun).chartAt z.x).source
noncomputable abbrev JBChartMembershipTest1Of (z : JBChartMembershipOf E) : Prop :=
  z.x ∈ ((ChartedSpace.mk z.d.atlas z.d.chartAt z.d.mem_chart_source z.d.chart_mem_atlas).chartAt z.x).source
end
section
structure JBGroupoidTransportOf (E : Type) [TopologicalSpace E] where
  g : StructureGroupoid E
  f : Structomorph g E E
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBGroupoidTransportFirstOf (z : JBGroupoidTransportOf E) : E :=
  (Structomorph.mk (G := StructureGroupoid.mk z.g.members z.g.trans' z.g.symm' z.g.id_mem' z.g.locality' z.g.mem_of_eqOnSource') z.f.toHomeomorph z.f.mem_groupoid).toHomeomorph z.x
noncomputable abbrev JBGroupoidTransportSecondOf (z : JBGroupoidTransportOf E) : E :=
  z.f.toHomeomorph z.x
noncomputable abbrev JBGroupoidTransportTest0Of (z : JBGroupoidTransportOf E) : Prop :=
  (Structomorph.mk (G := StructureGroupoid.mk z.g.members z.g.trans' z.g.symm' z.g.id_mem' z.g.locality' z.g.mem_of_eqOnSource') z.f.toHomeomorph z.f.mem_groupoid).toHomeomorph.symm (z.f.toHomeomorph z.x) = z.x
end
section
structure JBDifferentiableMonoidsOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : ModelWithCorners ℝ E E
  J : ModelWithCorners ℝ ℝ ℝ
  f : ContMDiffAddMonoidMorphism I I 1 E E
  g : ContMDiffMonoidMorphism J J 1 ℝ ℝ
  x : E
  a : ℝ
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBDifferentiableMonoidsPointOf (z : JBDifferentiableMonoidsOf E) : E :=
  z.x
noncomputable abbrev JBDifferentiableMonoidsTest0Of (z : JBDifferentiableMonoidsOf E) : Prop :=
  ContMDiffAddMonoidMorphism.mk z.f.toAddMonoidHom z.f.contMDiff_toFun (z.x + z.x) = z.f z.x + z.f z.x
noncomputable abbrev JBDifferentiableMonoidsTest1Of (z : JBDifferentiableMonoidsOf E) : Prop :=
  ContMDiffMonoidMorphism.mk z.g.toMonoidHom z.g.contMDiff_toFun (z.a * z.a) = z.g z.a * z.g z.a
end
section
structure JBWeightedPolygonAssemblyOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  v : Fin 3 → E
  w : Convexity.StdSimplex ℝ (Fin 3)
  i : Fin 3
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBWeightedPolygonAssemblyFirstOf (z : JBWeightedPolygonAssemblyOf E) : E :=
  (Convexity.StdSimplex.mk z.w.weights z.w.nonneg z.w.total).weights z.i • (Polygon.mk z.v).vertices z.i
noncomputable abbrev JBWeightedPolygonAssemblySecondOf (z : JBWeightedPolygonAssemblyOf E) : E :=
  z.w.weights z.i • z.v z.i
noncomputable abbrev JBWeightedPolygonAssemblyTest0Of (z : JBWeightedPolygonAssemblyOf E) : Prop :=
  (Convexity.StdSimplex.mk z.w.weights z.w.nonneg z.w.total).weights.sum (fun _ r => r) = 1
end
section
structure JBStieltjesValueOf (E : Type) [TopologicalSpace E] where
  f : StieltjesFunction ℝ
  a : ℝ
  b : ℝ
  h : a ≤ b
  g : ContinuousMap ℝ E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBStieltjesValueFirstOf (z : JBStieltjesValueOf E) : E :=
  z.g (StieltjesFunction.mk z.f z.f.mono' z.f.right_continuous' z.a)
noncomputable abbrev JBStieltjesValueSecondOf (z : JBStieltjesValueOf E) : E :=
  z.g (z.f z.a)
noncomputable abbrev JBStieltjesValueTest0Of (z : JBStieltjesValueOf E) : Prop :=
  StieltjesFunction.mk z.f z.f.mono' z.f.right_continuous' z.a ≤ StieltjesFunction.mk z.f z.f.mono' z.f.right_continuous' z.b
end
section
structure JBOperationTopologiesOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  s : Set E
  h : IsOpen s
  x : E
  u : Set ℝ
  k : IsOpen u
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBOperationTopologiesPointOf (z : JBOperationTopologiesOf E) : E :=
  z.x
noncomputable abbrev JBOperationTopologiesTest0Of (z : JBOperationTopologiesOf E) : Prop :=
  @IsOpen E (AddGroupTopology.mk (α := E) inferInstance inferInstance).toTopologicalSpace ((fun y => z.x + y) ⁻¹' z.s) ∧ @IsOpen (Multiplicative E) (GroupTopology.mk (α := Multiplicative E) inferInstance inferInstance).toTopologicalSpace ((fun y => z.x + Multiplicative.toAdd y) ⁻¹' z.s)
noncomputable abbrev JBOperationTopologiesTest1Of (z : JBOperationTopologiesOf E) : Prop :=
  @IsOpen ℝ (RingTopology.mk (R := ℝ) inferInstance inferInstance).toTopologicalSpace ((fun x : ℝ => x * x) ⁻¹' z.u)
end
section
structure JBBumpAndPartitionOf (E : Type) [TopologicalSpace E] where
  s : Set E
  p : PartitionOfUnity ℕ E s
  b : BumpCovering ℕ E s
  x : E
  h : x ∈ s
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBBumpAndPartitionPointOf (z : JBBumpAndPartitionOf E) : E :=
  z.x
noncomputable abbrev JBBumpAndPartitionTest0Of (z : JBBumpAndPartitionOf E) : Prop :=
  (∑ᶠ i, (PartitionOfUnity.mk (s := z.s) z.p.toFun z.p.locallyFinite' z.p.nonneg' z.p.sum_eq_one' z.p.sum_le_one').toFun i z.x) = 1
noncomputable abbrev JBBumpAndPartitionTest1Of (z : JBBumpAndPartitionOf E) : Prop :=
  ∃ i, (BumpCovering.mk (s := z.s) z.b.toFun z.b.locallyFinite' z.b.nonneg' z.b.le_one' z.b.eventuallyEq_one').toFun i z.x = 1
end
section
structure JBAbstractUniformCompletionOf (E : Type) [UniformSpace E] where
  c : AbstractCompletion.{0,0} E
  x : E
variable {E : Type} [UniformSpace E]
noncomputable abbrev JBAbstractUniformCompletionPointOf (z : JBAbstractUniformCompletionOf E) : E :=
  z.x
noncomputable abbrev JBAbstractUniformCompletionTest0Of (z : JBAbstractUniformCompletionOf E) : Prop :=
  @DenseRange (@CpltSepUniformSpace.mk z.c.space z.c.uniformStruct z.c.complete z.c.separation).α (@CpltSepUniformSpace.mk z.c.space z.c.uniformStruct z.c.complete z.c.separation).isUniformSpace.toTopologicalSpace E (AbstractCompletion.mk z.c.space z.c.coe z.c.uniformStruct z.c.complete z.c.separation z.c.isUniformInducing z.c.dense).coe
noncomputable abbrev JBAbstractUniformCompletionTest1Of (z : JBAbstractUniformCompletionOf E) : Prop :=
  z.c.coe z.x ∈ Set.range (AbstractCompletion.mk z.c.space z.c.coe z.c.uniformStruct z.c.complete z.c.separation z.c.isUniformInducing z.c.dense).coe
end
section
structure JBDiscreteClassOf (E : Type) [TopologicalSpace E] where
  q : DiscreteQuotient E
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBDiscreteClassPointOf (z : JBDiscreteClassOf E) : E :=
  z.x
noncomputable abbrev JBDiscreteClassTest0Of (z : JBDiscreteClassOf E) : Prop :=
  IsOpen ((DiscreteQuotient.mk z.q.toSetoid z.q.isOpen_setOfPred_rel).proj ⁻¹' {(DiscreteQuotient.mk z.q.toSetoid z.q.isOpen_setOfPred_rel).proj z.x})
noncomputable abbrev JBDiscreteClassTest1Of (z : JBDiscreteClassOf E) : Prop :=
  Continuous (DiscreteQuotient.mk z.q.toSetoid z.q.isOpen_setOfPred_rel).proj
end
section
structure JBGeometricFacesOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  k : Geometry.SimplicialComplex ℝ E
  s : Finset E
  t : Finset E
  hs : s ∈ k.faces
  ht : t ∈ k.faces
  x : E
  hx : x ∈ convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBGeometricFacesPointOf (z : JBGeometricFacesOf E) : E :=
  z.x
noncomputable abbrev JBGeometricFacesTest0Of (z : JBGeometricFacesOf E) : Prop :=
  z.s ∈ (Geometry.SimplicialComplex.mk (𝕜 := ℝ) z.k.toPreAbstractSimplicialComplex z.k.indep z.k.inter_subset_convexHull).faces ∧ AffineIndependent ℝ (fun i : z.s => (i : E))
noncomputable abbrev JBGeometricFacesTest1Of (z : JBGeometricFacesOf E) : Prop :=
  z.t ∈ (Geometry.SimplicialComplex.mk (𝕜 := ℝ) z.k.toPreAbstractSimplicialComplex z.k.indep z.k.inter_subset_convexHull).faces ∧ z.x ∈ convexHull ℝ ((z.s : Set E) ∩ z.t)
end
section
structure JBUniformBoundedImageOf (E : Type) [MetricSpace E] where
  f : E → E
  k : NNReal
  h : LipschitzWith k f
  s : Set E
  b : Bornology.IsBounded s
  x : E
  hx : x ∈ s
variable {E : Type} [MetricSpace E]
noncomputable abbrev JBUniformBoundedImageFirstOf (z : JBUniformBoundedImageOf E) : E :=
  (UniformSpaceCat.Hom.mk (X := UniformSpaceCat.of E) (Y := UniformSpaceCat.of E) ⟨z.f,z.h.uniformContinuous⟩).hom'.val z.x
noncomputable abbrev JBUniformBoundedImageSecondOf (z : JBUniformBoundedImageOf E) : E :=
  z.f z.x
noncomputable abbrev JBUniformBoundedImageTest0Of (z : JBUniformBoundedImageOf E) : Prop :=
  @Bornology.IsBounded E (Born.of E).str ((UniformSpaceCat.Hom.mk (X := UniformSpaceCat.of E) (Y := UniformSpaceCat.of E) ⟨z.f,z.h.uniformContinuous⟩).hom'.val '' z.s)
end
/-- a type equipped with a lattice structure -/
abbrev JBOrderObjectLat : Type _ := Σ A : Type, Lattice A
noncomputable abbrev JBOrderObjectLatProperty (x : JBOrderObjectLat) : Prop := by
  rcases x with ⟨A,h⟩
  exact letI := h; (Lat.mk A).carrier = A
/-- a type equipped with a distributive lattice structure -/
abbrev JBOrderObjectDistLat : Type _ := Σ A : Type, DistribLattice A
noncomputable abbrev JBOrderObjectDistLatProperty (x : JBOrderObjectDistLat) : Prop := by
  rcases x with ⟨A,h⟩
  exact letI := h; (DistLat.mk A).carrier = A
/-- a type equipped with a Heyting algebra structure -/
abbrev JBOrderObjectHeytAlg : Type _ := Σ A : Type, HeytingAlgebra A
noncomputable abbrev JBOrderObjectHeytAlgProperty (x : JBOrderObjectHeytAlg) : Prop := by
  rcases x with ⟨A,h⟩
  exact letI := h; (HeytAlg.mk A).carrier = A
/-- a lattice object and its order bounds -/
abbrev JBOrderBoundsBddLat : Type _ := Σ X : Lat.{0}, BoundedOrder X
noncomputable abbrev JBOrderBoundsBddLatProperty (x : JBOrderBoundsBddLat) : Prop := by
  rcases x with ⟨X,h⟩
  exact letI := h; (BddLat.mk X).toLat = X
/-- a distributive lattice object and its order bounds -/
abbrev JBOrderBoundsBddDistLat : Type _ := Σ X : DistLat.{0}, BoundedOrder X
noncomputable abbrev JBOrderBoundsBddDistLatProperty (x : JBOrderBoundsBddDistLat) : Prop := by
  rcases x with ⟨X,h⟩
  exact letI := h; (BddDistLat.mk X).toDistLat = X
/-- a partial order object and its order bounds -/
abbrev JBOrderBoundsBddOrd : Type _ := Σ X : PartOrd.{0}, BoundedOrder X
noncomputable abbrev JBOrderBoundsBddOrdProperty (x : JBOrderBoundsBddOrd) : Prop := by
  rcases x with ⟨X,h⟩
  exact letI := h; (BddOrd.mk X).toPartOrd = X
/-- a bounded distributive lattice object with an enumeration -/
abbrev JBFiniteOrderFinBddDistLat : Type _ := Σ X : BddDistLat.{0}, Fintype X
noncomputable abbrev JBFiniteOrderFinBddDistLatProperty (x : JBFiniteOrderFinBddDistLat) : Prop := by
  rcases x with ⟨X,h⟩
  exact letI := h; (FinBddDistLat.mk X).toBddDistLat = X
/-- a Boolean algebra object with an enumeration -/
abbrev JBFiniteOrderFinBoolAlg : Type _ := Σ X : BoolAlg.{0}, Fintype X
noncomputable abbrev JBFiniteOrderFinBoolAlgProperty (x : JBFiniteOrderFinBoolAlg) : Prop := by
  rcases x with ⟨X,h⟩
  exact letI := h; (FinBoolAlg.mk X).toBoolAlg = X
/-- a partial order object with an enumeration -/
abbrev JBFiniteOrderFinPartOrd : Type _ := Σ X : PartOrd.{0}, Fintype X
noncomputable abbrev JBFiniteOrderFinPartOrdProperty (x : JBFiniteOrderFinPartOrd) : Prop := by
  rcases x with ⟨X,h⟩
  exact letI := h; (FinPartOrd.mk X).toPartOrd = X
/-- a nonempty linear order object with an enumeration -/
abbrev JBFiniteNonemptyOrder : Type _ := Σ X : LinOrd.{0}, PLift (Nonempty X) × Fintype X
noncomputable abbrev JBFiniteNonemptyOrderProperty (x : JBFiniteNonemptyOrder) : Prop := by
  rcases x with ⟨X,⟨h⟩,i⟩
  exact letI := h; letI := i; (NonemptyFinLinOrd.mk X).toLinOrd = X
/-- an order map preserving both endpoints -/
abbrev JBPreservedOrderBounds : Type _ := Σ A B : Type, Σ _a : Preorder A, Σ _b : Preorder B, Σ _u : BoundedOrder A, Σ _v : BoundedOrder B, {f : A →o B // f ⊤ = ⊤ ∧ f ⊥ = ⊥}
noncomputable abbrev JBPreservedOrderBoundsProperty (x : JBPreservedOrderBounds) : Prop := by
  rcases x with ⟨A,B,h,i,u,v,f,p,q⟩
  exact letI := h; letI := i; letI := u; letI := v; ∀ x, BoundedOrderHom.mk f p q x = f x
/-- a lattice map between biheyting algebras -/
abbrev JBBiheytingUpgrade : Type _ := Σ A B : Type, Σ _a : BiheytingAlgebra A, Σ _b : BiheytingAlgebra B, LatticeHom A B
noncomputable abbrev JBBiheytingUpgradeProperty (x : JBBiheytingUpgrade) : Prop := by
  rcases x with ⟨A,B,h,i,f⟩
  exact letI := h; letI := i; ∀ (p : ∀ a b, f (a ⇨ b) = f a ⇨ f b) (q : ∀ a b, f (a \ b) = f a \ f b) x, BiheytingHom.mk f p q x = f x
/-- a nonempty directed lower set -/
abbrev JBLowerSetIdeal : Type _ := Σ A : Type, Σ _s : Preorder A, {s : LowerSet A // s.carrier.Nonempty ∧ DirectedOn (· ≤ ·) s.carrier}
noncomputable abbrev JBLowerSetIdealProperty (x : JBLowerSetIdeal) : Prop := by
  rcases x with ⟨A,h,s,n,d⟩
  exact letI := h; ∀ x, x ∈ Order.Ideal.mk s n d ↔ x ∈ s
/-- an order ideal of the dual preorder -/
abbrev JBDualOrderFilter : Type _ := Σ A : Type, Σ _s : Preorder A, Order.Ideal (OrderDual A)
noncomputable abbrev JBDualOrderFilterProperty (x : JBDualOrderFilter) : Prop := by
  rcases x with ⟨A,h,s⟩
  exact letI := h; (Order.PFilter.mk (P := A) s).dual = s
/-- an ideal and a filter of the same preorder -/
abbrev JBComplementaryPrimePair : Type _ := Σ A : Type, Σ _s : Preorder A, Order.Ideal A × Order.PFilter A
noncomputable abbrev JBComplementaryPrimePairProperty (x : JBComplementaryPrimePair) : Prop := by
  rcases x with ⟨A,h,s,t⟩
  exact letI := h; ∀ p : IsCompl (s : Set A) (t : Set A), let q := Order.Ideal.PrimePair.mk s t p; q.I = s ∧ q.F = t
/-- a nonempty subset of pairwise comparable elements -/
abbrev JBChainCarrierPresentation : Type _ := Σ A : Type, Σ _s : Preorder A, {s : Set A // s.Nonempty ∧ IsChain (· ≤ ·) s}
noncomputable abbrev JBChainCarrierPresentationProperty (x : JBChainCarrierPresentation) : Prop := by
  rcases x with ⟨A,h,s,n,p⟩
  exact letI := h; ∀ x, x ∈ NonemptyChain.mk s n p ↔ x ∈ s
/-- a maximal chain in a preorder -/
abbrev JBFlagCarrierPresentation : Type _ := Σ A : Type, Σ _s : Preorder A, {s : Set A // IsChain (· ≤ ·) s ∧ ∀ t, IsChain (· ≤ ·) t → s ⊆ t → s = t}
noncomputable abbrev JBFlagCarrierPresentationProperty (x : JBFlagCarrierPresentation) : Prop := by
  rcases x with ⟨A,h,s,p,m⟩
  exact letI := h; ∀ x, x ∈ Flag.mk s p (fun {_} => m _) ↔ x ∈ s
/-- a finite nonempty set of comparable elements -/
abbrev JBFiniteChainPresentation : Type _ := Σ A : Type, Σ _s : PartialOrder A, {s : Finset A // s.Nonempty ∧ ∀ a b : s, a ≤ b ∨ b ≤ a}
noncomputable abbrev JBFiniteChainPresentationProperty (x : JBFiniteChainPresentation) : Prop := by
  rcases x with ⟨A,h,s,n,p⟩
  exact letI := h; (PartialOrder.NonemptyFiniteChains.mk s n p).finset = s
/-- an extensive idempotent order endomorphism -/
abbrev JBClosureFromFixedPoints : Type _ := Σ A : Type, Σ _s : Preorder A, {f : A →o A // (∀ x, x ≤ f x) ∧ ∀ x, f (f x) = f x}
noncomputable abbrev JBClosureFromFixedPointsProperty (x : JBClosureFromFixedPoints) : Prop := by
  rcases x with ⟨A,h,f,u,p⟩
  exact letI := h; ∀ x, (ClosureOperator.mk f u p (fun y => f y = y) (by intros; rfl)).IsClosed (f x)
/-- an extensive meet endomorphism whose square lies below it -/
abbrev JBNucleusFixedPoints : Type _ := Σ A : Type, Σ _s : SemilatticeInf A, {f : InfHom A A // (∀ x, f (f x) ≤ f x) ∧ ∀ x, x ≤ f x}
noncomputable abbrev JBNucleusFixedPointsProperty (x : JBNucleusFixedPoints) : Prop := by
  rcases x with ⟨A,h,f,p,u⟩
  exact letI := h; ∀ x, Nucleus.mk f p u (f x) = f x
/-- a subset of a frame -/
abbrev JBClosedSublocale : Type _ := Σ A : Type, Σ _s : Order.Frame A, Set A
noncomputable abbrev JBClosedSublocaleProperty (x : JBClosedSublocale) : Prop := by
  rcases x with ⟨A,h,s⟩
  exact letI := h; ∀ (p : ∀ t ⊆ s, sInf t ∈ s) (q : ∀ a b, b ∈ s → a ⇨ b ∈ s), (Sublocale.mk s p q : Set A) = s
/-- a subset satisfying relative lower closure for the given predicate -/
abbrev JBRelativeLowerCarrier : Type _ := Σ A : Type, Σ _s : Preorder A, Σ P : A → Prop, {s : Set A // IsRelLowerSet s P}
noncomputable abbrev JBRelativeLowerCarrierProperty (x : JBRelativeLowerCarrier) : Prop := by
  rcases x with ⟨A,h,P,s,p⟩
  exact letI := h; ∀ x, x ∈ RelLowerSet.mk s p ↔ x ∈ s
/-- a subset satisfying relative upper closure for the given predicate -/
abbrev JBRelativeUpperCarrier : Type _ := Σ A : Type, Σ _s : Preorder A, Σ P : A → Prop, {s : Set A // IsRelUpperSet s P}
noncomputable abbrev JBRelativeUpperCarrierProperty (x : JBRelativeUpperCarrier) : Prop := by
  rcases x with ⟨A,h,P,s,p⟩
  exact letI := h; ∀ x, x ∈ RelUpperSet.mk s p ↔ x ∈ s
/-- a subset containing some upper bound of each singleton -/
abbrev JBCofinalCarrier : Type _ := Σ A : Type, Σ _s : Preorder A, {s : Set A // IsCofinal s}
noncomputable abbrev JBCofinalCarrierProperty (x : JBCofinalCarrier) : Prop := by
  rcases x with ⟨A,h,s,p⟩
  exact letI := h; ∀ x, x ∈ Order.Cofinal.mk s p ↔ x ∈ s
/-- a finite independent family without bottom -/
abbrev JBFinitePartitionAssembly : Type _ := Σ A : Type, Σ _s : Lattice A, Σ _b : OrderBot A, {s : Finset A // s.SupIndep id ∧ ⊥ ∉ s}
noncomputable abbrev JBFinitePartitionAssemblyProperty (x : JBFinitePartitionAssembly) : Prop := by
  rcases x with ⟨A,h,b,s,i,p⟩
  exact letI := h; letI := b; (Finpartition.mk s i rfl p).parts = s
/-- an independent set without bottom -/
abbrev JBCompletePartitionAssembly : Type _ := Σ A : Type, Σ _s : CompleteLattice A, {s : Set A // sSupIndep s ∧ ⊥ ∉ s}
noncomputable abbrev JBCompletePartitionAssemblyProperty (x : JBCompletePartitionAssembly) : Prop := by
  rcases x with ⟨A,h,s,i,p⟩
  exact letI := h; (Partition.mk s i p rfl).parts = s
/-- a sublattice of a complete lattice -/
abbrev JBCompleteSublatticeAssembly : Type _ := Σ A : Type, Σ _s : CompleteLattice A, Sublattice A
noncomputable abbrev JBCompleteSublatticeAssemblyProperty (x : JBCompleteSublatticeAssembly) : Prop := by
  rcases x with ⟨A,h,s⟩
  exact letI := h; ∀ (u : ∀ t : Set A, t ⊆ s → sSup t ∈ s) (v : ∀ t : Set A, t ⊆ s → sInf t ∈ s), (CompleteSublattice.mk s (fun {_} => u _) (fun {_} => v _) : Set A) = (s : Set A)
/-- an extent and intent each equal to the polar of the other -/
abbrev JBFormalConceptAssembly : Type _ := Σ A B : Type, Σ r : A → B → Prop, Σ u : Set A, Σ v : Set B, PLift (upperPolar r u = v ∧ lowerPolar r v = u)
noncomputable abbrev JBFormalConceptAssemblyProperty (x : JBFormalConceptAssembly) : Prop := by
  rcases x with ⟨A,B,r,u,v,⟨h,i⟩⟩
  exact let c := Concept.mk u v h i; c.extent = u ∧ c.intent = v
/-- an embedding between two relations -/
abbrev JBInitialEmbeddingAssembly : Type _ := Σ A B : Type, Σ r : A → A → Prop, Σ s : B → B → Prop, RelEmbedding r s
noncomputable abbrev JBInitialEmbeddingAssemblyProperty (x : JBInitialEmbeddingAssembly) : Prop := by
  rcases x with ⟨A,B,r,s,e⟩
  exact ∀ (p : ∀ a b, s b (e a) → b ∈ Set.range e) x, InitialSeg.mk e p x = e x
/-- an embedding and a proposed bound of its range -/
abbrev JBPrincipalEmbeddingAssembly : Type _ := Σ A B : Type, Σ r : A → A → Prop, Σ s : B → B → Prop, RelEmbedding r s × B
noncomputable abbrev JBPrincipalEmbeddingAssemblyProperty (x : JBPrincipalEmbeddingAssembly) : Prop := by
  rcases x with ⟨A,B,r,s,e,b⟩
  exact ∀ (p : ∀ y, y ∈ Set.range e ↔ s y b), let t := PrincipalSeg.mk e b p; t.top = b ∧ ∀ x, t x = e x
/-- a partial order and an embedding of a type into its carrier -/
abbrev JBInjectiveOrderPullback : Type _ := Σ A : Type, Σ _s : PartialOrder A, Σ B : Type, B ↪ A
noncomputable abbrev JBInjectiveOrderPullbackProperty (x : JBInjectiveOrderPullback) : Prop := by
  rcases x with ⟨A,h,B,e⟩
  exact letI := h; let p := @Preorder.mk B ⟨fun x y => e x ≤ e y⟩ ⟨fun x y => e x < e y⟩ (fun _ => le_rfl) (fun _ _ _ a b => le_trans a b) (fun _ _ => lt_iff_le_not_ge); let q := @PartialOrder.mk B p (fun _ _ a b => e.injective (le_antisymm a b)); ∀ x y, q.le x y ↔ e x ≤ e y
/-- a circular order and an embedding of a type into its carrier -/
abbrev JBInjectiveCircularPullback : Type _ := Σ A : Type, Σ _s : CircularOrder A, Σ B : Type, B ↪ A
noncomputable abbrev JBInjectiveCircularPullbackProperty (x : JBInjectiveCircularPullback) : Prop := by
  rcases x with ⟨A,h,B,e⟩
  exact letI := h; let p := @CircularPreorder.mk B ⟨fun x y z => btw (e x) (e y) (e z)⟩ ⟨fun x y z => sbtw (e x) (e y) (e z)⟩ (fun _ => h.btw_refl _) (fun {_ _ _} b => h.btw_cyclic_left b) (fun {_ _ _} => h.sbtw_iff_btw_not_btw) (fun {_ _ _ _} a b => h.sbtw_trans_left a b); let q := @CircularPartialOrder.mk B p (fun {_ _ _} a b => (h.btw_antisymm a b).imp (fun u => e.injective u) (Or.imp (fun u => e.injective u) (fun u => e.injective u))); let t := @CircularOrder.mk B q (fun _ _ _ => h.btw_total _ _ _); ∀ x y z, t.btw x y z ↔ btw (e x) (e y) (e z)
/-- a Galois connection between two preorders -/
abbrev JBCanonicalGaloisInsertion : Type _ := Σ A : Type, Σ _s : Preorder A, Σ B : Type, Σ _b : Preorder B, Σ l : A → B, Σ u : B → A, PLift (GaloisConnection l u)
noncomputable abbrev JBCanonicalGaloisInsertionProperty (x : JBCanonicalGaloisInsertion) : Prop := by
  rcases x with ⟨A,h,B,i,l,u,⟨g⟩⟩
  exact letI := h; letI := i; ∀ (p : ∀ x, x ≤ l (u x)) x (q : u (l x) ≤ x), (GaloisInsertion.mk (fun y _ => l y) g p (fun _ _ => rfl)).choice x q = l x
/-- a Galois connection between two preorders -/
abbrev JBCanonicalGaloisCoinsertion : Type _ := Σ A : Type, Σ _s : Preorder A, Σ B : Type, Σ _b : Preorder B, Σ l : A → B, Σ u : B → A, PLift (GaloisConnection l u)
noncomputable abbrev JBCanonicalGaloisCoinsertionProperty (x : JBCanonicalGaloisCoinsertion) : Prop := by
  rcases x with ⟨A,h,B,i,l,u,⟨g⟩⟩
  exact letI := h; letI := i; ∀ (p : ∀ x, u (l x) ≤ x) x (q : x ≤ l (u x)), (GaloisCoinsertion.mk (fun y _ => u y) g p (fun _ _ => rfl)).choice x q = u x
/-- a proper filter admitting no strictly finer proper filter -/
abbrev JBMaximalFilterAssembly : Type _ := Σ A : Type, Σ f : Filter A, PLift f.NeBot × PLift (∀ g : Filter A, g.NeBot → g ≤ f → f ≤ g)
noncomputable abbrev JBMaximalFilterAssemblyProperty (x : JBMaximalFilterAssembly) : Prop := by
  rcases x with ⟨A,f,⟨h⟩,⟨i⟩⟩
  exact (Ultrafilter.mk f h i).toFilter = f
/-- a directed subset of a complete lattice -/
abbrev JBLatticeDirectedJoin : Type _ := Σ A : Type, Σ _s : CompleteLattice A, {s : Set A // DirectedOn (· ≤ ·) s}
noncomputable abbrev JBLatticeDirectedJoinProperty (x : JBLatticeDirectedJoin) : Prop := by
  rcases x with ⟨A,h,s,_p⟩
  exact letI := h; let q := @CompletePartialOrder.mk A _ _ _ (fun t _ => isLUB_sSup t); @SupSet.sSup A q.toSupSet s = sSup s
/-- a nonempty subset bounded above in a complete lattice -/
abbrev JBLatticeConditionalJoin : Type _ := Σ A : Type, Σ _s : CompleteLattice A, {s : Set A // s.Nonempty ∧ BddAbove s}
noncomputable abbrev JBLatticeConditionalJoinProperty (x : JBLatticeConditionalJoin) : Prop := by
  rcases x with ⟨A,h,s,_p⟩
  exact letI := h; let q := @ConditionallyCompleteLattice.mk A _ _ _ (fun t _ _ => isLUB_sSup t) (fun t _ _ => isGLB_sInf t); @SupSet.sSup A q.toSupSet s = sSup s
/-- a nonempty subset bounded below in a complete lattice -/
abbrev JBLatticeConditionalMeet : Type _ := Σ A : Type, Σ _s : CompleteLattice A, {s : Set A // s.Nonempty ∧ BddBelow s}
noncomputable abbrev JBLatticeConditionalMeetProperty (x : JBLatticeConditionalMeet) : Prop := by
  rcases x with ⟨A,h,s,_p⟩
  exact letI := h; let q := @ConditionallyCompleteLattice.mk A _ _ _ (fun t _ _ => isLUB_sSup t) (fun t _ _ => isGLB_sInf t); @InfSet.sInf A q.toInfSet s = sInf s
/-- an increasing sequence in a complete lattice -/
abbrev JBLatticeChainJoin : Type _ := Σ A : Type, Σ _s : CompleteLattice A, OmegaCompletePartialOrder.Chain A
noncomputable abbrev JBLatticeChainJoinProperty (x : JBLatticeChainJoin) : Prop := by
  rcases x with ⟨A,h,c⟩
  exact letI := h; let q := @OmegaCompletePartialOrder.mk A _ (fun d => ⨆ i, d i) (fun d i => le_iSup d i) (fun _ _ u => iSup_le u); q.ωSup c = ⨆ i, c i
section
open CategoryTheory
structure JQGaloisAssemblyData where
  R : Type
  [r : Field R]
  A : Type
  [a : Field A]
  [u : Algebra R A]
  S : IntermediateField R A
  [i : FiniteDimensional R S]
  [j : IsGalois R S]
  y : S
  z : S
/-- Finite Galois intermediate field diagram. -/
noncomputable abbrev JQGaloisAssemblyInput : Type 1 :=
  JQGaloisAssemblyData
noncomputable abbrev JQGaloisAssemblyLaw0 (x : JQGaloisAssemblyInput) : Prop := letI := x.r; letI := x.a; letI := x.u; letI := x.i; letI := x.j; x.y.val * x.z.val - x.y.val ∈ (FiniteGaloisIntermediateField.mk x.S).toIntermediateField
end
section
open CategoryTheory
structure JQFieldLiftAssemblyData where
  R : Type
  [r : Field R]
  A : Type
  [a : Field A]
  [u : Algebra R A]
  K : Type
  [k : Field K]
  [uK : Algebra R K]
  S : IntermediateField R A
  f : S →ₐ[R] K
  y : S
  z : S
/-- Intermediate field embedding diagram. -/
noncomputable abbrev JQFieldLiftAssemblyInput : Type 1 :=
  JQFieldLiftAssemblyData
noncomputable abbrev JQFieldLiftAssemblyLaw0 (x : JQFieldLiftAssemblyInput) : Prop := letI := x.r; letI := x.a; letI := x.u; letI := x.k; letI := x.uK; (IntermediateField.Lifts.mk (F := x.R) (E := x.A) (K := x.K) x.S x.f).emb (x.y * x.z) = x.f x.y * x.f x.z
end
section
open CategoryTheory
structure JQLocalizationAssemblyData where
  M : Type
  N : Type
  [m : CommMonoid M]
  [n : CommMonoid N]
  S : Submonoid M
  f : M →ₙ* N
  h : S.IsLocalizationMap f
  y : M
  z : S
/-- Multiplicative localization diagram. -/
noncomputable abbrev JQLocalizationAssemblyInput : Type 1 :=
  JQLocalizationAssemblyData
noncomputable abbrev JQLocalizationAssemblyLaw0 (x : JQLocalizationAssemblyInput) : Prop := letI := x.m; letI := x.n; (Submonoid.LocalizationMap.mk (S := x.S) x.f x.h).toMulHom (x.y * x.z.val) = x.f x.y * x.f x.z.val
end
section
open CategoryTheory
structure JQAddLocalizationAssemblyData where
  M : Type
  N : Type
  [m : AddCommMonoid M]
  [n : AddCommMonoid N]
  S : AddSubmonoid M
  f : M →ₙ+ N
  h : S.IsLocalizationMap f
  y : M
  z : S
/-- Additive localization diagram. -/
noncomputable abbrev JQAddLocalizationAssemblyInput : Type 1 :=
  JQAddLocalizationAssemblyData
noncomputable abbrev JQAddLocalizationAssemblyLaw0 (x : JQAddLocalizationAssemblyInput) : Prop := letI := x.m; letI := x.n; (AddSubmonoid.LocalizationMap.mk (S := x.S) x.f x.h).toAddHom (x.y + x.z.val) = x.f x.y + x.f x.z.val
end
section
open CategoryTheory
structure JQRepresentationAssemblyData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  [t : TopologicalSpace M]
  [a : IsTopologicalAddGroup M]
  G : Type
  [g : Monoid G]
  f : G →* (M →L[R] M)
  y : M
  s : G
  tG : G
/-- Continuous representation action diagram. -/
noncomputable abbrev JQRepresentationAssemblyInput : Type 1 :=
  JQRepresentationAssemblyData
noncomputable abbrev JQRepresentationAssemblyLaw0 (x : JQRepresentationAssemblyInput) : Prop := letI := x.r; letI := x.m; letI := x.u; letI := x.t; letI := x.a; letI := x.g; (ContRepresentation.ofMonoidHom x.f) (x.s * x.tG) x.y = x.f x.s (x.f x.tG x.y)
end
section
open CategoryTheory
structure JQContinuousIntertwinerData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  [t : TopologicalSpace M]
  [a : IsTopologicalAddGroup M]
  G : Type
  [g : Monoid G]
  ρ : ContRepresentation R G M
  σ : ContRepresentation R G M
  e : M ≃L[R] M
  h : ∀ t, e.toContinuousLinearMap.comp (ρ t) = (σ t).comp e.toContinuousLinearMap
  y : M
  b : G
/-- Continuous representation equivalence diagram. -/
noncomputable abbrev JQContinuousIntertwinerInput : Type 1 :=
  JQContinuousIntertwinerData
noncomputable abbrev JQContinuousIntertwinerLaw0 (x : JQContinuousIntertwinerInput) : Prop := letI := x.r; letI := x.m; letI := x.u; letI := x.t; letI := x.a; letI := x.g; (ContRepresentation.Equiv.mk'' (π₁ := x.ρ) (π₂ := x.σ) x.e x.e.continuous x.h).symm (ContIntertwiningMap.mk (π₁ := x.ρ) (π₂ := x.σ) x.e.toContinuousLinearMap x.h (x.ρ x.b x.y)) = x.ρ x.b x.y
noncomputable abbrev JQContinuousIntertwinerLaw1 (x : JQContinuousIntertwinerInput) : Prop := letI := x.r; letI := x.m; letI := x.u; letI := x.t; letI := x.a; letI := x.g; ContIntertwiningMap.mk (π₁ := x.ρ) (π₂ := x.σ) x.e.toContinuousLinearMap x.h (x.ρ x.b x.y) = x.σ x.b (x.e x.y)
end
section
open CategoryTheory
structure JQLieRinehartSubobjectData where
  A : Type
  [a : CommRing A]
  L : Type
  [l : LieRing L]
  [m : Module A L]
  S : Submodule A L
  h : ∀ {y z}, y ∈ S → z ∈ S → ⁅y,z⁆ ∈ S
  y : S
  z : S
  c : A
/-- Bracket stable module diagram. -/
noncomputable abbrev JQLieRinehartSubobjectInput : Type 1 :=
  JQLieRinehartSubobjectData
noncomputable abbrev JQLieRinehartSubobjectLaw0 (x : JQLieRinehartSubobjectInput) : Prop := letI := x.a; letI := x.l; letI := x.m; x.c • ⁅x.y.val,x.z.val⁆ ∈ (LieRinehartSubalgebra.mk x.S x.h).toSubmodule
end
section
open CategoryTheory
structure JQAlgebraExtensionAssemblyData where
  R : Type
  S : Type
  A : Type
  [r : CommRing R]
  [s : CommRing S]
  [a : CommRing A]
  [u : Algebra R A]
  [v : Algebra A S]
  [w : Algebra R S]
  [t : IsScalarTower R A S]
  f : S → A
  h : ∀ y, algebraMap A S (f y) = y
  y : S
  z : S
/-- Split algebra extension diagram. -/
noncomputable abbrev JQAlgebraExtensionAssemblyInput : Type 1 :=
  JQAlgebraExtensionAssemblyData
noncomputable abbrev JQAlgebraExtensionAssemblyLaw0 (x : JQAlgebraExtensionAssemblyInput) : Prop := letI := x.r; letI := x.s; letI := x.a; letI := x.u; letI := x.v; letI := x.w; letI := x.t; algebraMap x.A x.S ((Algebra.Extension.mk (R := x.R) x.A x.f x.h).σ x.y * x.f x.z) = x.y * x.z
end
section
open CategoryTheory
structure JQGeneratorComparisonData where
  R : Type
  S : Type
  [r : CommRing R]
  [s : CommRing S]
  [u : Algebra R S]
  I : Type
  J : Type
  P : Algebra.Generators R S I
  Q : Algebra.Generators R S J
  f : I → Q.Ring
  h : ∀ i, MvPolynomial.aeval Q.val (f i) = P.val i
  i : I
/-- Algebra generator comparison diagram. -/
noncomputable abbrev JQGeneratorComparisonInput : Type 1 :=
  JQGeneratorComparisonData
noncomputable abbrev JQGeneratorComparisonLaw0 (x : JQGeneratorComparisonInput) : Prop := letI := x.r; letI := x.s; letI := x.u; MvPolynomial.aeval x.Q.val ((Algebra.Generators.Hom.mk (P := x.P) (P' := x.Q) x.f x.h).val x.i) = x.P.val x.i
end
section
open CategoryTheory
structure JQAlgebraPresentationAssemblyData where
  R : Type
  S : Type
  [r : CommRing R]
  [s : CommRing S]
  [u : Algebra R S]
  I : Type
  J : Type
  P : Algebra.Generators R S I
  f : J → P.Ring
  h : Ideal.span (Set.range f) = P.ker
  j : J
/-- Algebra relations diagram. -/
noncomputable abbrev JQAlgebraPresentationAssemblyInput : Type 1 :=
  JQAlgebraPresentationAssemblyData
noncomputable abbrev JQAlgebraPresentationAssemblyLaw0 (x : JQAlgebraPresentationAssemblyInput) : Prop := letI := x.r; letI := x.s; letI := x.u; (Algebra.Presentation.mk x.P x.f x.h).relation x.j ∈ x.P.ker
end
section
open CategoryTheory
structure JQCancelSemigroupConstructionData where
  A : Type
  [m : Semigroup A]
  [l : IsLeftCancelMul A]
  [r : IsRightCancelMul A]
  y : A
  z : A
  b : A
  d : A
/-- Multiplicative semigroup cancellation diagram. -/
noncomputable abbrev JQCancelSemigroupConstructionInput : Type 1 :=
  JQCancelSemigroupConstructionData
noncomputable abbrev JQCancelSemigroupConstructionLaw0 (x : JQCancelSemigroupConstructionInput) : Prop := letI := x.m; letI := x.l; letI := x.r; letI op0 : LeftCancelSemigroup x.A := LeftCancelSemigroup.mk; letI op1 : RightCancelSemigroup x.A := RightCancelSemigroup.mk; @Mul.mul x.A op0.toMul x.b (@Mul.mul x.A op1.toMul x.y x.d) = x.b * (x.z * x.d) ↔ x.y = x.z
end
section
open CategoryTheory
structure JQAddCancelSemigroupConstructionData where
  A : Type
  [m : AddSemigroup A]
  [l : IsLeftCancelAdd A]
  [r : IsRightCancelAdd A]
  y : A
  z : A
  b : A
  d : A
/-- Additive semigroup cancellation diagram. -/
noncomputable abbrev JQAddCancelSemigroupConstructionInput : Type 1 :=
  JQAddCancelSemigroupConstructionData
noncomputable abbrev JQAddCancelSemigroupConstructionLaw0 (x : JQAddCancelSemigroupConstructionInput) : Prop := letI := x.m; letI := x.l; letI := x.r; letI op0 : AddLeftCancelSemigroup x.A := AddLeftCancelSemigroup.mk; letI op1 : AddRightCancelSemigroup x.A := AddRightCancelSemigroup.mk; @Add.add x.A op0.toAdd x.b (@Add.add x.A op1.toAdd x.y x.d) = x.b + (x.z + x.d) ↔ x.y = x.z
end
/-- a partial transition, an initial state and a number of steps within a budget -/
abbrev JBExactTransitionBudget : Type _ := Σ A : Type, Σ _f : A → Option A, Σ _a : A, Σ m : ℕ, {n : ℕ // n ≤ m}
noncomputable abbrev JBExactTransitionBudgetProperty (x : JBExactTransitionBudget) : Prop := by
  rcases x with ⟨A,f,a,m,n,h⟩
  exact let b := (flip bind f)^[n] (some a); let r : StateTransition.EvalsTo f a b := .mk n rfl; let t : StateTransition.EvalsToInTime f a b m := .mk r h; t.steps = n
/-- a partition of the vertices into independent sets -/
abbrev JBIndependentPartFamily : Type _ := Σ V : Type, Σ G : SimpleGraph V, {s : Set (Set V) // Setoid.IsPartition s ∧ ∀ t ∈ s, IsAntichain G.Adj t}
noncomputable abbrev JBIndependentPartFamilyProperty (x : JBIndependentPartFamily) : Prop := by
  rcases x with ⟨V,G,s,h,i⟩
  exact (@SimpleGraph.Partition.mk V G s h i).parts = s
/-- an injective placement of vertices in a metric space with every edge of length one and a marked vertex -/
abbrev JBMarkedDistanceDrawing : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ E : Type, Σ _s : MetricSpace E, Σ _v : V, {p : V ↪ E // ∀ u w, G.Adj u w → dist (p u) (p w) = 1}
noncomputable abbrev JBMarkedDistanceDrawingProperty (x : JBMarkedDistanceDrawing) : Prop := by
  rcases x with ⟨V,G,E,h,v,p,i⟩
  exact letI := h; (@SimpleGraph.UnitDistEmbedding.mk V G E h p (fun {x y} => i x y)).p v = p v
section EnrichedIdentityImage
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3306QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  A : Type
  [a : EnrichedCategory C A]
  B : Type
  [b : EnrichedCategory C B]
  F : EnrichedFunctor C A B
  X : A
abbrev JFNewCat3306QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3306QData C
open Classical in
noncomputable abbrev JFNewCat3306QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3306QInputOf C) : (letI := S.m; letI := S.a; letI := S.b; MonoidalCategoryStruct.tensorUnit C ⟶ S.b.Hom (S.F.obj S.X) (S.F.obj S.X)) := letI := S.m; letI := S.a; letI := S.b; let e := EnrichedCategory.mk (V := C) (C := S.A) S.a.Hom S.a.id S.a.comp S.a.id_comp S.a.comp_id S.a.assoc; let f := EnrichedFunctor.mk (V := C) (C := S.A) (D := S.B) S.F.obj S.F.map S.F.map_id S.F.map_comp; e.id S.X ≫ f.map S.X S.X
open Classical in
noncomputable abbrev JFNewCat3306QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3306QInputOf C) : (letI := S.m; letI := S.a; letI := S.b; MonoidalCategoryStruct.tensorUnit C ⟶ S.b.Hom (S.F.obj S.X) (S.F.obj S.X)) := letI := S.m; letI := S.a; letI := S.b; eId C (S.F.obj S.X)
end EnrichedIdentityImage
section EnrichedNaturalitySquare
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3307QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  A : Type
  [a : EnrichedCategory C A]
  B : Type
  [b : EnrichedCategory C B]
  F : EnrichedFunctor C A B
  G : EnrichedFunctor C A B
  t : EnrichedNatTrans F G
  X : ForgetEnrichment C A
  Y : ForgetEnrichment C A
  f : X ⟶ Y
abbrev JFNewCat3307QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3307QData C
open Classical in
noncomputable abbrev JFNewCat3307QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3307QInputOf C) : Prop := letI := S.m; letI := S.a; letI := S.b; let t := EnrichedNatTrans.mk (F := S.F) (G := S.G) S.t.out; S.F.forget.map S.f ≫ t.out.app S.Y = t.out.app S.X ≫ S.G.forget.map S.f
end EnrichedNaturalitySquare
section InternalGroupInverse
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3308QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : CartesianMonoidalCategory C]
  X : C
  [t : GrpObj X]
abbrev JFNewCat3308QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3308QData C
open Classical in
noncomputable abbrev JFNewCat3308QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3308QInputOf C) : S.X ⟶ S.X := letI := S.m; let a := MonObj.mk (X := S.X) S.t.one S.t.mul S.t.one_mul S.t.mul_one S.t.mul_assoc; let t := GrpObj.mk (X := S.X) (toMonObj := a) S.t.inv S.t.left_inv S.t.right_inv; CartesianMonoidalCategory.lift t.inv (𝟙 S.X) ≫ t.mul
open Classical in
noncomputable abbrev JFNewCat3308QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3308QInputOf C) : S.X ⟶ S.X := letI := S.m; SemiCartesianMonoidalCategory.toUnit S.X ≫ S.t.one
end InternalGroupInverse
section InternalAddGroupInverse
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3309QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : CartesianMonoidalCategory C]
  X : C
  [t : AddGrpObj X]
abbrev JFNewCat3309QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3309QData C
open Classical in
noncomputable abbrev JFNewCat3309QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3309QInputOf C) : S.X ⟶ S.X := letI := S.m; let a := AddMonObj.mk (X := S.X) S.t.zero S.t.add S.t.zero_add S.t.add_zero S.t.add_assoc; let t := AddGrpObj.mk (X := S.X) (toAddMonObj := a) S.t.neg S.t.left_neg S.t.right_neg; CartesianMonoidalCategory.lift t.neg (𝟙 S.X) ≫ t.add
open Classical in
noncomputable abbrev JFNewCat3309QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3309QInputOf C) : S.X ⟶ S.X := letI := S.m; SemiCartesianMonoidalCategory.toUnit S.X ≫ S.t.zero
end InternalAddGroupInverse
section CommutativeComonoidCounit
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3310QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [b : BraidedCategory C]
  X : C
  [t : ComonObj X]
  [c : IsCommComonObj X]
abbrev JFNewCat3310QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3310QData C
open Classical in
noncomputable abbrev JFNewCat3310QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3310QInputOf C) : (letI := S.m; S.X ⟶ MonoidalCategoryStruct.tensorObj (MonoidalCategoryStruct.tensorUnit C) S.X) := letI := S.m; letI := S.b; let t := ComonObj.mk (X := S.X) S.t.counit S.t.comul S.t.counit_comul S.t.comul_counit S.t.comul_assoc; let c := CommComon.mk S.X (comon := t) (comm := S.c); c.comon.comul ≫ MonoidalCategoryStruct.whiskerRight c.comon.counit S.X
open Classical in
noncomputable abbrev JFNewCat3310QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3310QInputOf C) : (letI := S.m; S.X ⟶ MonoidalCategoryStruct.tensorObj (MonoidalCategoryStruct.tensorUnit C) S.X) := letI := S.m; (MonoidalCategoryStruct.leftUnitor S.X).inv
end CommutativeComonoidCounit
section HopfAntipodeComposite
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3311QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [b : BraidedCategory C]
  X : C
  [t : HopfObj X]
abbrev JFNewCat3311QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3311QData C
open Classical in
noncomputable abbrev JFNewCat3311QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3311QInputOf C) : S.X ⟶ S.X := letI := S.m; letI := S.b; let r := BimonObj.mk (M := S.X) (toMonObj := S.t.toMonObj) (toComonObj := S.t.toComonObj) S.t.mul_comul S.t.one_comul S.t.mul_counit S.t.one_counit; let t := HopfObj.mk (X := S.X) (toBimonObj := r) S.t.antipode S.t.antipode_left S.t.antipode_right; let h := Hopf.mk S.X (hopf := t); h.hopf.comul ≫ MonoidalCategoryStruct.whiskerRight h.hopf.antipode S.X ≫ h.hopf.mul
open Classical in
noncomputable abbrev JFNewCat3311QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3311QInputOf C) : S.X ⟶ S.X := letI := S.m; letI := S.b; S.t.counit ≫ S.t.one
end HopfAntipodeComposite
section CommutativeRingInternalUnit
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3312QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : CartesianMonoidalCategory C]
  [b : BraidedCategory C]
  X : C
  [t : CommRingObj X]
abbrev JFNewCat3312QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3312QData C
open Classical in
noncomputable abbrev JFNewCat3312QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3312QInputOf C) : (letI := S.m; MonoidalCategoryStruct.tensorObj (MonoidalCategoryStruct.tensorUnit C) S.X ⟶ S.X) := letI := S.m; letI := S.b; let r := RingObj.mk (R := S.X) (toAddGrpObj := S.t.toAddGrpObj) (toIsCommAddMonObj := S.t.toIsCommAddMonObj) (toMonObj := S.t.toMonObj) S.t.mul_add S.t.add_mul; let t := CommRingObj.mk (R := S.X) (toRingObj := r) (toIsCommMonObj := S.t.toIsCommMonObj); MonoidalCategoryStruct.whiskerRight t.one S.X ≫ t.mul
open Classical in
noncomputable abbrev JFNewCat3312QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3312QInputOf C) : (letI := S.m; MonoidalCategoryStruct.tensorObj (MonoidalCategoryStruct.tensorUnit C) S.X ⟶ S.X) := letI := S.m; (MonoidalCategoryStruct.leftUnitor S.X).hom
end CommutativeRingInternalUnit
section SchemeFiberCompatibility
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3313QData (C : Type) where
  X : AlgebraicGeometry.Scheme.{0}
  Y : AlgebraicGeometry.Scheme.{0}
  B : AlgebraicGeometry.Scheme.{0}
  f : X ⟶ B
  g : Y ⟶ B
  t : C → AlgebraicGeometry.Scheme.Pullback.Triplet f g
abbrev JFNewCat3313QInputOf (C : Type) := JFNewCat3313QData C
open Classical in
noncomputable abbrev JFNewCat3313QLawOf {C : Type} (S : JFNewCat3313QInputOf C) : Prop := let X := AlgebraicGeometry.Scheme.mk S.X.toLocallyRingedSpace S.X.local_affine; let f : X ⟶ S.B := AlgebraicGeometry.Scheme.Hom.mk (X := X) (Y := S.B) S.f.toLRSHom'; ∀ i : C, let t := S.t i; let p := AlgebraicGeometry.Scheme.Pullback.Triplet.mk (f := f) (g := S.g) t.x t.y t.s t.hx t.hy; f p.x = S.g p.y
end SchemeFiberCompatibility
section DenseOpenInverseLaw
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3314QData (C : Type) where
  X : AlgebraicGeometry.Scheme.{0}
  Y : AlgebraicGeometry.Scheme.{0}
  t : C → AlgebraicGeometry.Scheme.PartialIso X Y
abbrev JFNewCat3314QInputOf (C : Type) := JFNewCat3314QData C
open Classical in
noncomputable abbrev JFNewCat3314QLawOf {C : Type} (S : JFNewCat3314QInputOf C) : Prop := ∀ i : C, let t := S.t i; let e := AlgebraicGeometry.Scheme.PartialIso.mk (X := S.X) (Y := S.Y) t.source t.dense_source t.target t.dense_target t.iso; e.iso.hom ≫ e.iso.inv = 𝟙 _
end DenseOpenInverseLaw
section AffineChartLifts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3315QData (C : Type) where
  X : AlgebraicGeometry.Scheme.{0}
  P : MorphismProperty AlgebraicGeometry.Scheme.{0}
  t : AlgebraicGeometry.Scheme.AffineCover.{0} P X
  u : C → X
abbrev JFNewCat3315QInputOf (C : Type) := JFNewCat3315QData C
open Classical in
noncomputable abbrev JFNewCat3315QLawOf {C : Type} (S : JFNewCat3315QInputOf C) : Prop := let t := AlgebraicGeometry.Scheme.AffineCover.mk (P := S.P) (S := S.X) S.t.I₀ S.t.X S.t.f S.t.idx S.t.covers S.t.map_prop; ∀ i : C, S.u i ∈ Set.range (t.f (t.idx (S.u i)))
end AffineChartLifts
section IdealSheafSupportPoints
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3316QData (C : Type) where
  X : AlgebraicGeometry.Scheme.{0}
  t : AlgebraicGeometry.Scheme.IdealSheafData X
  u : C → X
  h : ∀ i, u i ∈ t.supportSet
abbrev JFNewCat3316QInputOf (C : Type) := JFNewCat3316QData C
open Classical in
noncomputable abbrev JFNewCat3316QLawOf {C : Type} (S : JFNewCat3316QInputOf C) : Prop := let t := AlgebraicGeometry.Scheme.IdealSheafData.mk (X := S.X) S.t.ideal S.t.map_ideal_basicOpen S.t.supportSet S.t.supportSet_eq_iInter_zeroLocus; ∀ i : C, ∀ U : S.X.affineOpens, S.u i ∈ S.X.zeroLocus (U := U.1) (t.ideal U)
end IdealSheafSupportPoints
section ProjectiveSpectrumExclusion
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3317QData (C : Type) where
  [r : CommRing C]
  σ : Type
  [s : SetLike σ C]
  [a : AddSubmonoidClass σ C]
  G : ℕ → σ
  [g : GradedRing G]
  t : ProjectiveSpectrum G
abbrev JFNewCat3317QInputOf (C : Type) := JFNewCat3317QData C
open Classical in
noncomputable abbrev JFNewCat3317QLawOf {C : Type} (S : JFNewCat3317QInputOf C) : Prop := letI := S.r; letI := S.s; letI := S.a; letI := S.g; let x := ProjectiveSpectrum.mk (𝒜 := S.G) S.t.asHomogeneousIdeal S.t.isPrime S.t.not_irrelevant_le; ¬ HomogeneousIdeal.irrelevant S.G ≤ x.asHomogeneousIdeal
end ProjectiveSpectrumExclusion
section ValuativeSquareEquality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3318QData (C : Type) where
  X : AlgebraicGeometry.Scheme.{0}
  Y : AlgebraicGeometry.Scheme.{0}
  f : X ⟶ Y
  t : C → AlgebraicGeometry.ValuativeCommSq f
abbrev JFNewCat3318QInputOf (C : Type) := JFNewCat3318QData C
open Classical in
noncomputable abbrev JFNewCat3318QLawOf {C : Type} (S : JFNewCat3318QInputOf C) : Prop := ∀ i : C, let t := S.t i; letI := t.commRing; letI := t.domain; letI := t.valuationRing; letI := t.field; letI := t.algebra; letI := t.isFractionRing; let d := AlgebraicGeometry.ValuativeCommSq.mk (f := S.f) t.R t.K t.i₁ t.i₂ t.commSq; d.i₁ ≫ S.f = AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap t.R t.K)) ≫ d.i₂
end ValuativeSquareEquality
section BicategoricalAdjointTriangle
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3319QData (C : Type) where
  [c : Bicategory.{0,0} C]
  X : C
  Y : C
  f : X ⟶ Y
  g : Y ⟶ X
  t : Bicategory.Adjunction f g
abbrev JFNewCat3319QInputOf (C : Type) := JFNewCat3319QData C
open Classical in
noncomputable abbrev JFNewCat3319QLawOf {C : Type} (S : JFNewCat3319QInputOf C) : Prop := letI := S.c; let e := Bicategory.Adjunction.mk (f := S.f) (g := S.g) S.t.unit S.t.counit S.t.left_triangle S.t.right_triangle; let l := Bicategory.LeftAdjoint.mk S.f e; let r := Bicategory.RightAdjoint.mk S.g e; Bicategory.leftZigzag l.adj.unit r.adj.counit = (Bicategory.leftUnitor S.f).hom ≫ (Bicategory.rightUnitor S.f).inv
end BicategoricalAdjointTriangle
section BicategoricalEquivalenceUnit
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3320QData (C : Type) where
  [c : Bicategory.{0,0} C]
  X : C
  Y : C
  t : Bicategory.Equivalence X Y
abbrev JFNewCat3320QInputOf (C : Type) := JFNewCat3320QData C
open Classical in
noncomputable abbrev JFNewCat3320QLawOf {C : Type} (S : JFNewCat3320QInputOf C) : Prop := letI := S.c; let e := Bicategory.Equivalence.mk S.t.hom S.t.inv S.t.unit S.t.counit S.t.left_triangle; e.unit.hom ≫ e.unit.inv = 𝟙 _
end BicategoricalEquivalenceUnit
section BicategoricalRetractSource
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3321QData (C : Type) where
  [c : Bicategory.{0,0} C]
  U : C
  V : C
  X : C
  Y : C
  f : X ⟶ Y
  g : U ⟶ V
  t : Bicategory.RetractArrow₁ g f
abbrev JFNewCat3321QInputOf (C : Type) := JFNewCat3321QData C
open Classical in
noncomputable abbrev JFNewCat3321QLawOf {C : Type} (S : JFNewCat3321QInputOf C) : Prop := letI := S.c; let t := Bicategory.RetractArrow₁.mk (f' := S.g) (f := S.f) S.t.i₁ S.t.r₁ S.t.i₂ S.t.r₂ S.t.id₁ S.t.id₂ S.t.commi S.t.commr S.t.comm; t.id₁.hom ≫ t.id₁.inv = 𝟙 _
end BicategoricalRetractSource
section StrictBicategoricalComposition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3322QData (C : Type) where
  [c : Bicategory.{0,0} C]
  D : Type
  [d : Bicategory.{0,0} D]
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
  t : StrictPseudofunctorCore C D
abbrev JFNewCat3322QInputOf (C : Type) := JFNewCat3322QData C
open Classical in
noncomputable abbrev JFNewCat3322QLawOf {C : Type} (S : JFNewCat3322QInputOf C) : Prop := letI := S.c; letI := S.d; let t := StrictPseudofunctorPreCore.mk S.t.toPrelaxFunctor S.t.map_id S.t.map_comp S.t.map₂_whisker_left S.t.map₂_whisker_right; let F := StrictPseudofunctorCore.mk t S.t.map₂_left_unitor S.t.map₂_right_unitor S.t.map₂_associator; F.map (S.f ≫ S.g) = F.map S.f ≫ F.map S.g
end StrictBicategoricalComposition
section StrictPseudofunctorComparison
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3323QData (C : Type) where
  [c : Bicategory.{0,0} C]
  D : Type
  [d : Bicategory.{0,0} D]
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
  t : StrictPseudofunctor C D
abbrev JFNewCat3323QInputOf (C : Type) := JFNewCat3323QData C
open Classical in
noncomputable abbrev JFNewCat3323QLawOf {C : Type} (S : JFNewCat3323QInputOf C) : Prop := letI := S.c; letI := S.d; let t := Pseudofunctor.mk S.t.toPrelaxFunctor S.t.mapId S.t.mapComp S.t.map₂_whisker_left S.t.map₂_whisker_right S.t.map₂_associator S.t.map₂_left_unitor S.t.map₂_right_unitor; let f := StrictlyUnitaryPseudofunctor.mk t S.t.map_id S.t.mapId_eq_eqToIso; let F := StrictPseudofunctor.mk f S.t.map_comp S.t.mapComp_eq_eqToIso; F.mapComp S.f S.g = eqToIso (F.map_comp S.f S.g)
end StrictPseudofunctorComparison
section LaxFunctorComparisonIso
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3324QData (C : Type) where
  [c : Bicategory.{0,0} C]
  D : Type
  [d : Bicategory.{0,0} D]
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
  t : LaxFunctor C D
  e : t.PseudoCore
abbrev JFNewCat3324QInputOf (C : Type) := JFNewCat3324QData C
open Classical in
noncomputable abbrev JFNewCat3324QLawOf {C : Type} (S : JFNewCat3324QInputOf C) : Prop := letI := S.c; letI := S.d; let F := LaxFunctor.mk S.t.toPrelaxFunctor S.t.mapId S.t.mapComp S.t.mapComp_naturality_left S.t.mapComp_naturality_right S.t.map₂_associator S.t.map₂_leftUnitor S.t.map₂_rightUnitor; let e := LaxFunctor.PseudoCore.mk (F := F) S.e.mapIdIso S.e.mapCompIso S.e.mapIdIso_inv S.e.mapCompIso_inv; (e.mapCompIso S.f S.g).inv = F.mapComp S.f S.g
end LaxFunctorComparisonIso
section OplaxFunctorComparisonIso
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3325QData (C : Type) where
  [c : Bicategory.{0,0} C]
  D : Type
  [d : Bicategory.{0,0} D]
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
  t : OplaxFunctor C D
  e : t.PseudoCore
abbrev JFNewCat3325QInputOf (C : Type) := JFNewCat3325QData C
open Classical in
noncomputable abbrev JFNewCat3325QLawOf {C : Type} (S : JFNewCat3325QInputOf C) : Prop := letI := S.c; letI := S.d; let F := OplaxFunctor.mk S.t.toPrelaxFunctor S.t.mapId S.t.mapComp S.t.mapComp_naturality_left S.t.mapComp_naturality_right S.t.map₂_associator S.t.map₂_leftUnitor S.t.map₂_rightUnitor; let e := OplaxFunctor.PseudoCore.mk (F := F) S.e.mapIdIso S.e.mapCompIso S.e.mapIdIso_hom S.e.mapCompIso_hom; (e.mapCompIso S.f S.g).hom = F.mapComp S.f S.g
end OplaxFunctorComparisonIso
section StrictlyUnitaryLaxFunctorCoreIdentity
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3326QData (C : Type) where
  [c : Bicategory.{0,0} C]
  D : Type
  [d : Bicategory.{0,0} D]
  X : C
  t : StrictlyUnitaryLaxFunctorCore C D
abbrev JFNewCat3326QInputOf (C : Type) := JFNewCat3326QData C
open Classical in
noncomputable abbrev JFNewCat3326QLawOf {C : Type} (S : JFNewCat3326QInputOf C) : Prop := letI := S.c; letI := S.d; let t := StrictlyUnitaryLaxFunctorCore.mk (B := C) (C := S.D) S.t.obj S.t.map S.t.map_id S.t.map₂ S.t.map₂_id S.t.map₂_comp S.t.mapComp S.t.mapComp_naturality_left S.t.mapComp_naturality_right S.t.map₂_leftUnitor S.t.map₂_rightUnitor S.t.map₂_associator; t.map (𝟙 S.X) = 𝟙 (t.obj S.X)
end StrictlyUnitaryLaxFunctorCoreIdentity
section StrictlyUnitaryPseudofunctorCoreIdentity
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3327QData (C : Type) where
  [c : Bicategory.{0,0} C]
  D : Type
  [d : Bicategory.{0,0} D]
  X : C
  t : StrictlyUnitaryPseudofunctorCore C D
abbrev JFNewCat3327QInputOf (C : Type) := JFNewCat3327QData C
open Classical in
noncomputable abbrev JFNewCat3327QLawOf {C : Type} (S : JFNewCat3327QInputOf C) : Prop := letI := S.c; letI := S.d; let t := StrictlyUnitaryPseudofunctorCore.mk (B := C) (C := S.D) S.t.obj S.t.map S.t.map_id S.t.map₂ S.t.map₂_id S.t.map₂_comp S.t.mapComp S.t.map₂_whisker_left S.t.map₂_whisker_right S.t.map₂_left_unitor S.t.map₂_right_unitor S.t.map₂_associator; t.map (𝟙 S.X) = 𝟙 (t.obj S.X)
end StrictlyUnitaryPseudofunctorCoreIdentity
section LaxFunctorLaxModificationSquare
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3328QData (C : Type) where
  [c : Bicategory.{0,0} C]
  D : Type
  [d : Bicategory.{0,0} D]
  X : C
  Y : C
  f : X ⟶ Y
  F : LaxFunctor C D
  G : LaxFunctor C D
  A : Lax.LaxTrans F G
  B : Lax.LaxTrans F G
  t : Lax.LaxTrans.Modification (F := F) (G := G) A B
abbrev JFNewCat3328QInputOf (C : Type) := JFNewCat3328QData C
open Classical in
noncomputable abbrev JFNewCat3328QLawOf {C : Type} (S : JFNewCat3328QInputOf C) : Prop := letI := S.c; letI := S.d; let A := Lax.LaxTrans.mk (F := S.F) (G := S.G) S.A.app S.A.naturality S.A.naturality_naturality S.A.naturality_id S.A.naturality_comp; let m := Lax.LaxTrans.Modification.mk (F := S.F) (G := S.G) (η := A) (θ := S.B) S.t.app S.t.naturality; let t := Lax.LaxTrans.Hom.of (F := S.F) (G := S.G) (η := A) (θ := S.B) m; Bicategory.whiskerRight (t.as.app S.X) (S.G.map S.f) ≫ S.B.naturality S.f = A.naturality S.f ≫ Bicategory.whiskerLeft (S.F.map S.f) (t.as.app S.Y)
end LaxFunctorLaxModificationSquare
section LaxFunctorOplaxModificationSquare
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3329QData (C : Type) where
  [c : Bicategory.{0,0} C]
  D : Type
  [d : Bicategory.{0,0} D]
  X : C
  Y : C
  f : X ⟶ Y
  F : LaxFunctor C D
  G : LaxFunctor C D
  A : Lax.OplaxTrans F G
  B : Lax.OplaxTrans F G
  t : Lax.OplaxTrans.Modification (F := F) (G := G) A B
abbrev JFNewCat3329QInputOf (C : Type) := JFNewCat3329QData C
open Classical in
noncomputable abbrev JFNewCat3329QLawOf {C : Type} (S : JFNewCat3329QInputOf C) : Prop := letI := S.c; letI := S.d; let A := Lax.OplaxTrans.mk (F := S.F) (G := S.G) S.A.app S.A.naturality S.A.naturality_naturality S.A.naturality_id S.A.naturality_comp; let m := Lax.OplaxTrans.Modification.mk (F := S.F) (G := S.G) (η := A) (θ := S.B) S.t.app S.t.naturality; let t := Lax.OplaxTrans.Hom.of (F := S.F) (G := S.G) (η := A) (θ := S.B) m; Bicategory.whiskerLeft (S.F.map S.f) (t.as.app S.Y) ≫ S.B.naturality S.f = A.naturality S.f ≫ Bicategory.whiskerRight (t.as.app S.X) (S.G.map S.f)
end LaxFunctorOplaxModificationSquare
section OplaxFunctorLaxModificationSquare
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3330QData (C : Type) where
  [c : Bicategory.{0,0} C]
  D : Type
  [d : Bicategory.{0,0} D]
  X : C
  Y : C
  f : X ⟶ Y
  F : OplaxFunctor C D
  G : OplaxFunctor C D
  A : Oplax.LaxTrans F G
  B : Oplax.LaxTrans F G
  t : Oplax.LaxTrans.Modification (F := F) (G := G) A B
abbrev JFNewCat3330QInputOf (C : Type) := JFNewCat3330QData C
open Classical in
noncomputable abbrev JFNewCat3330QLawOf {C : Type} (S : JFNewCat3330QInputOf C) : Prop := letI := S.c; letI := S.d; let A := Oplax.LaxTrans.mk (F := S.F) (G := S.G) S.A.app S.A.naturality S.A.naturality_naturality S.A.naturality_id S.A.naturality_comp; let m := Oplax.LaxTrans.Modification.mk (F := S.F) (G := S.G) (η := A) (θ := S.B) S.t.app S.t.naturality; let t := Oplax.LaxTrans.Hom.of (F := S.F) (G := S.G) (η := A) (θ := S.B) m; Bicategory.whiskerRight (t.as.app S.X) (S.G.map S.f) ≫ S.B.naturality S.f = A.naturality S.f ≫ Bicategory.whiskerLeft (S.F.map S.f) (t.as.app S.Y)
end OplaxFunctorLaxModificationSquare
section OplaxFunctorOplaxModificationSquare
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3331QData (C : Type) where
  [c : Bicategory.{0,0} C]
  D : Type
  [d : Bicategory.{0,0} D]
  X : C
  Y : C
  f : X ⟶ Y
  F : OplaxFunctor C D
  G : OplaxFunctor C D
  A : Oplax.OplaxTrans F G
  B : Oplax.OplaxTrans F G
  t : Oplax.OplaxTrans.Modification (F := F) (G := G) A B
abbrev JFNewCat3331QInputOf (C : Type) := JFNewCat3331QData C
open Classical in
noncomputable abbrev JFNewCat3331QLawOf {C : Type} (S : JFNewCat3331QInputOf C) : Prop := letI := S.c; letI := S.d; let A := Oplax.OplaxTrans.mk (F := S.F) (G := S.G) S.A.app S.A.naturality S.A.naturality_naturality S.A.naturality_id S.A.naturality_comp; let m := Oplax.OplaxTrans.Modification.mk (F := S.F) (G := S.G) (η := A) (θ := S.B) S.t.app S.t.naturality; let t := Oplax.OplaxTrans.Hom.of (F := S.F) (G := S.G) (η := A) (θ := S.B) m; Bicategory.whiskerLeft (S.F.map S.f) (t.as.app S.Y) ≫ S.B.naturality S.f = A.naturality S.f ≫ Bicategory.whiskerRight (t.as.app S.X) (S.G.map S.f)
end OplaxFunctorOplaxModificationSquare
section OplaxFunctorStrongModificationSquare
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3332QData (C : Type) where
  [c : Bicategory.{0,0} C]
  D : Type
  [d : Bicategory.{0,0} D]
  X : C
  Y : C
  f : X ⟶ Y
  F : OplaxFunctor C D
  G : OplaxFunctor C D
  A : Oplax.StrongTrans F G
  B : Oplax.StrongTrans F G
  t : Oplax.StrongTrans.Modification (F := F) (G := G) A B
abbrev JFNewCat3332QInputOf (C : Type) := JFNewCat3332QData C
open Classical in
noncomputable abbrev JFNewCat3332QLawOf {C : Type} (S : JFNewCat3332QInputOf C) : Prop := letI := S.c; letI := S.d; let A := Oplax.StrongTrans.mk (F := S.F) (G := S.G) S.A.app S.A.naturality S.A.naturality_naturality S.A.naturality_id S.A.naturality_comp; let m := Oplax.StrongTrans.Modification.mk (F := S.F) (G := S.G) (η := A) (θ := S.B) S.t.app S.t.naturality; let t := Oplax.StrongTrans.Hom.of (F := S.F) (G := S.G) (η := A) (θ := S.B) m; Bicategory.whiskerLeft (S.F.map S.f) (t.as.app S.Y) ≫ (S.B.naturality S.f).hom = (A.naturality S.f).hom ≫ Bicategory.whiskerRight (t.as.app S.X) (S.G.map S.f)
end OplaxFunctorStrongModificationSquare
section PseudofunctorStrongModificationSquare
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3333QData (C : Type) where
  [c : Bicategory.{0,0} C]
  D : Type
  [d : Bicategory.{0,0} D]
  X : C
  Y : C
  f : X ⟶ Y
  F : Pseudofunctor C D
  G : Pseudofunctor C D
  A : Pseudofunctor.StrongTrans F G
  B : Pseudofunctor.StrongTrans F G
  t : Pseudofunctor.StrongTrans.Modification (F := F) (G := G) A B
abbrev JFNewCat3333QInputOf (C : Type) := JFNewCat3333QData C
open Classical in
noncomputable abbrev JFNewCat3333QLawOf {C : Type} (S : JFNewCat3333QInputOf C) : Prop := letI := S.c; letI := S.d; let A := Pseudofunctor.StrongTrans.mk (F := S.F) (G := S.G) S.A.app S.A.naturality S.A.naturality_naturality S.A.naturality_id S.A.naturality_comp; let m := Pseudofunctor.StrongTrans.Modification.mk (F := S.F) (G := S.G) (η := A) (θ := S.B) S.t.app S.t.naturality; let t := Pseudofunctor.StrongTrans.Hom.of (F := S.F) (G := S.G) (η := A) (θ := S.B) m; Bicategory.whiskerLeft (S.F.map S.f) (t.as.app S.Y) ≫ (S.B.naturality S.f).hom = (A.naturality S.f).hom ≫ Bicategory.whiskerRight (t.as.app S.X) (S.G.map S.f)
end PseudofunctorStrongModificationSquare
section LaxNaturalityIso
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3334QData (C : Type) where
  [c : Bicategory.{0,0} C]
  D : Type
  [d : Bicategory.{0,0} D]
  X : C
  Y : C
  f : X ⟶ Y
  F : LaxFunctor C D
  G : LaxFunctor C D
  A : Lax.LaxTrans F G
  t : Lax.LaxTrans.StrongCore (F := F) (G := G) A
abbrev JFNewCat3334QInputOf (C : Type) := JFNewCat3334QData C
open Classical in
noncomputable abbrev JFNewCat3334QLawOf {C : Type} (S : JFNewCat3334QInputOf C) : Prop := letI := S.c; letI := S.d; let t := Lax.LaxTrans.StrongCore.mk (F := S.F) (G := S.G) (η := S.A) S.t.naturality S.t.naturality_hom; (t.naturality S.f).hom = S.A.naturality S.f
end LaxNaturalityIso
section OplaxNaturalityIso
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3335QData (C : Type) where
  [c : Bicategory.{0,0} C]
  D : Type
  [d : Bicategory.{0,0} D]
  X : C
  Y : C
  f : X ⟶ Y
  F : OplaxFunctor C D
  G : OplaxFunctor C D
  A : Oplax.OplaxTrans F G
  t : Oplax.OplaxTrans.StrongCore (F := F) (G := G) A
abbrev JFNewCat3335QInputOf (C : Type) := JFNewCat3335QData C
open Classical in
noncomputable abbrev JFNewCat3335QLawOf {C : Type} (S : JFNewCat3335QInputOf C) : Prop := letI := S.c; letI := S.d; let t := Oplax.OplaxTrans.StrongCore.mk (F := S.F) (G := S.G) (η := S.A) S.t.naturality S.t.naturality_hom; (t.naturality S.f).hom = S.A.naturality S.f
end OplaxNaturalityIso
section CategoryCellSquare
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3336QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : D ⥤ C
  G : D ⥤ C
  t : F ⟶ G
  X : D
  Y : D
  f : X ⟶ Y
abbrev JFNewCat3336QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3336QData C
open Classical in
noncomputable abbrev JFNewCat3336QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3336QInputOf C) : (letI := S.d; S.F.obj S.X ⟶ S.G.obj S.Y) := letI := S.d; let A : Cat.{0,0} := Bundled.mk (c := Category.{0,0}) S.D (inferInstance); let F := Cat.Hom.ofFunctor (C := A) (D := Cat.of C) S.F; let G := Cat.Hom.ofFunctor (C := A) (D := Cat.of C) S.G; let t := Cat.Hom₂.ofNatTrans (F := F) (G := G) S.t; F.toFunctor.map S.f ≫ t.toNatTrans.app S.Y
open Classical in
noncomputable abbrev JFNewCat3336QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3336QInputOf C) : (letI := S.d; S.F.obj S.X ⟶ S.G.obj S.Y) := letI := S.d; S.t.app S.X ≫ S.G.map S.f
end CategoryCellSquare
section GrothendieckBaseComposition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3337QData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Cat.{0,0}
  X : Grothendieck F
  Y : Grothendieck F
  Z : Grothendieck F
  f : X ⟶ Y
  g : Y ⟶ Z
abbrev JFNewCat3337QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3337QData C
open Classical in
noncomputable abbrev JFNewCat3337QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3337QInputOf C) : S.X.base ⟶ S.Z.base := let f : S.X ⟶ S.Y := Grothendieck.Hom.mk (X := S.X) (Y := S.Y) S.f.base S.f.fiber; (f ≫ S.g).base
open Classical in
noncomputable abbrev JFNewCat3337QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3337QInputOf C) : S.X.base ⟶ S.Z.base := S.f.base ≫ S.g.base
end GrothendieckBaseComposition
section CategoryIsoObjectInverse
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3338QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  t : IsoCat C D
  X : C
abbrev JFNewCat3338QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3338QData C
open Classical in
noncomputable abbrev JFNewCat3338QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3338QInputOf C) : Prop := letI := S.d; let t := IsoCat.mk S.t.functor S.t.inverse S.t.unit_eq S.t.counit_eq; t.inverse.obj (t.functor.obj S.X) = S.X
end CategoryIsoObjectInverse
section SmallCategorySetComposition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3339QData (C : Type) where
  A : SmallCategoryOfSet C
  X : A.obj
  Y : A.obj
  f : A.hom X Y
abbrev JFNewCat3339QInputOf (C : Type) := JFNewCat3339QData C
open Classical in
noncomputable abbrev JFNewCat3339QLawOf {C : Type} (S : JFNewCat3339QInputOf C) : Prop := let a := SmallCategoryOfSet.mk S.A.obj S.A.hom S.A.id S.A.comp S.A.id_comp S.A.comp_id S.A.assoc; a.comp (a.id S.X) S.f = S.f
end SmallCategorySetComposition
section SmallCategoryArrowEncoding
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3340QData (C : Type) [Leanify.Types.SmallCategory C] where
  U : Type
  A : CoreSmallCategoryOfSet U C
  X : A.obj
  Y : A.obj
  f : A.objEquiv X ⟶ A.objEquiv Y
abbrev JFNewCat3340QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3340QData C
open Classical in
noncomputable abbrev JFNewCat3340QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3340QInputOf C) : S.A.objEquiv S.X ⟶ S.A.objEquiv S.Y := let a := CoreSmallCategoryOfSet.mk (Ω := S.U) (C := C) S.A.obj S.A.hom S.A.objEquiv S.A.homEquiv; let e := a.homEquiv (X := S.X) (Y := S.Y); e (e.symm S.f)
open Classical in
noncomputable abbrev JFNewCat3340QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3340QInputOf C) : S.A.objEquiv S.X ⟶ S.A.objEquiv S.Y := S.f
end SmallCategoryArrowEncoding
section EffectiveFamilyDescentComponent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3341QData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  X : I → C
  Y : C
  Z : C
  f : ∀ i, X i ⟶ Y
  t : EffectiveEpiFamilyStruct X f
  e : ∀ i, X i ⟶ Z
  h : ∀ {T : C} (i j : I) (a : T ⟶ X i) (b : T ⟶ X j), a ≫ f i = b ≫ f j → a ≫ e i = b ≫ e j
  i : I
abbrev JFNewCat3341QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3341QData C
open Classical in
noncomputable abbrev JFNewCat3341QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3341QInputOf C) : S.X S.i ⟶ S.Z := let t := EffectiveEpiFamilyStruct.mk (X := S.X) (π := S.f) S.t.desc S.t.fac S.t.uniq; S.f S.i ≫ t.desc S.e S.h
open Classical in
noncomputable abbrev JFNewCat3341QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3341QInputOf C) : S.X S.i ⟶ S.Z := S.e S.i
end EffectiveFamilyDescentComponent
section CategoricalPullbackSquareComponent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3342QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  U : Type
  [u : Leanify.Types.SmallCategory U]
  V : Type
  [v : Leanify.Types.SmallCategory V]
  F : D ⥤ C
  G : U ⥤ C
  A : CategoricalPullback.CatCommSqOver F G V
  B : CategoricalPullback.CatCommSqOver F G V
  t : A ⟶ B
  i : V
abbrev JFNewCat3342QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3342QData C
open Classical in
noncomputable abbrev JFNewCat3342QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3342QInputOf C) : (letI := S.d; letI := S.u; letI := S.v; S.F.obj (S.A.fst.obj S.i) ⟶ S.G.obj (S.B.snd.obj S.i)) := letI := S.d; letI := S.u; letI := S.v; let A := CategoricalPullback.CatCommSqOver.mk (F := S.F) (G := S.G) S.A.fst S.A.snd S.A.iso; let t := CategoricalPullback.CatCommSqOver.Hom.mk (x := A) (y := S.B) S.t.fst S.t.snd S.t.w; S.F.map (t.fst.app S.i) ≫ S.B.iso.hom.app S.i
open Classical in
noncomputable abbrev JFNewCat3342QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3342QInputOf C) : (letI := S.d; letI := S.u; letI := S.v; S.F.obj (S.A.fst.obj S.i) ⟶ S.G.obj (S.B.snd.obj S.i)) := letI := S.d; letI := S.u; letI := S.v; S.A.iso.hom.app S.i ≫ S.G.map (S.t.snd.app S.i)
end CategoricalPullbackSquareComponent

section
structure JBAddExtendedMonoidOf (E : Type) [TopologicalSpace E] where
  p : ENormedAddCommMonoid E
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBAddExtendedMonoidPointOf (z : JBAddExtendedMonoidOf E) : E :=
  z.x
noncomputable abbrev JBAddExtendedMonoidTest0Of (z : JBAddExtendedMonoidOf E) : Prop :=
  Continuous (@enorm E (@ESeminormedAddCommMonoid.mk E _ (@ESeminormedAddMonoid.mk E _ (@ContinuousENorm.mk E _ z.p.toENorm z.p.continuous_enorm) z.p.toAddMonoid z.p.enorm_zero z.p.enorm_add_le) z.p.add_comm).toENorm)
noncomputable abbrev JBAddExtendedMonoidTest1Of (z : JBAddExtendedMonoidOf E) : Prop :=
  letI := z.p; (@enorm E (@ENormedAddCommMonoid.mk E _ (@ESeminormedAddCommMonoid.mk E _ (@ESeminormedAddMonoid.mk E _ (@ContinuousENorm.mk E _ z.p.toENorm z.p.continuous_enorm) z.p.toAddMonoid z.p.enorm_zero z.p.enorm_add_le) z.p.add_comm) z.p.enorm_eq_zero).toENorm z.x = 0 ↔ z.x = 0) ∧ (@enorm E (@ENormedAddMonoid.mk E _ (@ESeminormedAddMonoid.mk E _ (@ContinuousENorm.mk E _ z.p.toENorm z.p.continuous_enorm) z.p.toAddMonoid z.p.enorm_zero z.p.enorm_add_le) z.p.enorm_eq_zero).toENorm z.x = 0 ↔ z.x = 0)
end
section
structure JBExtendedMonoidOf (E : Type) [TopologicalSpace E] where
  p : ENormedCommMonoid E
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBExtendedMonoidPointOf (z : JBExtendedMonoidOf E) : E :=
  z.x
noncomputable abbrev JBExtendedMonoidTest0Of (z : JBExtendedMonoidOf E) : Prop :=
  Continuous (@enorm E (@ESeminormedCommMonoid.mk E _ (@ESeminormedMonoid.mk E _ (@ContinuousENorm.mk E _ z.p.toENorm z.p.continuous_enorm) z.p.toMonoid z.p.enorm_zero z.p.enorm_mul_le) z.p.mul_comm).toENorm)
noncomputable abbrev JBExtendedMonoidTest1Of (z : JBExtendedMonoidOf E) : Prop :=
  letI := z.p; (@enorm E (@ENormedCommMonoid.mk E _ (@ESeminormedCommMonoid.mk E _ (@ESeminormedMonoid.mk E _ (@ContinuousENorm.mk E _ z.p.toENorm z.p.continuous_enorm) z.p.toMonoid z.p.enorm_zero z.p.enorm_mul_le) z.p.mul_comm) z.p.enorm_eq_zero).toENorm z.x = 0 ↔ z.x = 1) ∧ (@enorm E (@ENormedMonoid.mk E _ (@ESeminormedMonoid.mk E _ (@ContinuousENorm.mk E _ z.p.toENorm z.p.continuous_enorm) z.p.toMonoid z.p.enorm_zero z.p.enorm_mul_le) z.p.enorm_eq_zero).toENorm z.x = 0 ↔ z.x = 1)
end
section
structure JBWeakDistanceOf (E : Type) [TopologicalSpace E] where
  p : WeakEMetricSpace E
  x : E
  y : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBWeakDistancePointOf (z : JBWeakDistanceOf E) : E :=
  z.x
noncomputable abbrev JBWeakDistanceTest0Of (z : JBWeakDistanceOf E) : Prop :=
  @edist E (@WeakPseudoEMetricSpace.mk E _ z.p.toEDist z.p.edist_self z.p.edist_comm z.p.edist_triangle z.p.topology_le z.p.topology_eq_on_restrict).toEDist z.x z.y = @edist E z.p.toEDist z.y z.x
noncomputable abbrev JBWeakDistanceTest1Of (z : JBWeakDistanceOf E) : Prop :=
  @edist E (@WeakEMetricSpace.mk E _ (@WeakPseudoEMetricSpace.mk E _ z.p.toEDist z.p.edist_self z.p.edist_comm z.p.edist_triangle z.p.topology_le z.p.topology_eq_on_restrict) z.p.eq_of_edist_eq_zero).toEDist z.x z.y = 0 → z.x = z.y
end
section
structure JBContractiveGroupMapOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : NormedAddGroupHom E E
  h : f.NormNoninc
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBContractiveGroupMapFirstOf (z : JBContractiveGroupMapOf E) : E :=
  (@SemiNormedGrp.Hom.mk (SemiNormedGrp.of E) (SemiNormedGrp.of E) z.f).hom' z.x
noncomputable abbrev JBContractiveGroupMapSecondOf (z : JBContractiveGroupMapOf E) : E :=
  (@SemiNormedGrp₁.Hom.mk (SemiNormedGrp₁.of E) (SemiNormedGrp₁.of E) z.f z.h).hom' z.x
noncomputable abbrev JBContractiveGroupMapTest0Of (z : JBContractiveGroupMapOf E) : Prop :=
  ‖(@SemiNormedGrp₁.Hom.mk (SemiNormedGrp₁.of E) (SemiNormedGrp₁.of E) z.f z.h).hom' z.x‖ ≤ ‖z.x‖
end
section
structure JBSFiniteKernelArrowOf (E : Type) [MeasurableSpace E] where
  k : ProbabilityTheory.Kernel E E
  h : ProbabilityTheory.IsSFiniteKernel k
  s : Set E
  t : Set E
  hs : MeasurableSet s
  ht : MeasurableSet t
  hst : s ⊆ t
  x : E
variable {E : Type} [MeasurableSpace E]
noncomputable abbrev JBSFiniteKernelArrowPointOf (z : JBSFiniteKernelArrowOf E) : E :=
  z.x
noncomputable abbrev JBSFiniteKernelArrowTest0Of (z : JBSFiniteKernelArrowOf E) : Prop :=
  (@SFinKer.Hom.mk (SFinKer.of E) (SFinKer.of E) z.k z.h).hom z.x z.s ≤ (@SFinKer.Hom.mk (SFinKer.of E) (SFinKer.of E) z.k z.h).hom z.x z.t
noncomputable abbrev JBSFiniteKernelArrowTest1Of (z : JBSFiniteKernelArrowOf E) : Prop :=
  (@SFinKer.Hom.mk (SFinKer.of E) (SFinKer.of E) z.k z.h).hom z.x ∅ = 0
end
section
structure JBSchwartzTransformOf (E : Type) [TopologicalSpace E] where
  f : SchwartzMap ℝ ℂ
  t : ℝ
  g : ContinuousMap ℂ E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBSchwartzTransformFirstOf (z : JBSchwartzTransformOf E) : E :=
  z.g ((@FourierTransform.mk (SchwartzMap ℝ ℂ) (SchwartzMap ℝ ℂ) FourierTransform.fourier).fourier z.f z.t)
noncomputable abbrev JBSchwartzTransformSecondOf (z : JBSchwartzTransformOf E) : E :=
  z.g (FourierTransform.fourier z.f z.t)
noncomputable abbrev JBSchwartzTransformTest0Of (z : JBSchwartzTransformOf E) : Prop :=
  (@FourierTransformInv.mk (SchwartzMap ℝ ℂ) (SchwartzMap ℝ ℂ) FourierTransformInv.fourierInv).fourierInv ((@FourierTransform.mk (SchwartzMap ℝ ℂ) (SchwartzMap ℝ ℂ) FourierTransform.fourier).fourier z.f) = z.f
end
section
structure JBSchwartzDifferentiationOf (E : Type) [TopologicalSpace E] where
  f : SchwartzMap ℝ ℝ
  t : ℝ
  v : ℝ
  g : ContinuousMap ℝ E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBSchwartzDifferentiationFirstOf (z : JBSchwartzDifferentiationOf E) : E :=
  z.g ((@Laplacian.mk (SchwartzMap ℝ ℝ) (SchwartzMap ℝ ℝ) Laplacian.laplacian).laplacian z.f z.t)
noncomputable abbrev JBSchwartzDifferentiationSecondOf (z : JBSchwartzDifferentiationOf E) : E :=
  z.g (Laplacian.laplacian z.f z.t)
noncomputable abbrev JBSchwartzDifferentiationTest0Of (z : JBSchwartzDifferentiationOf E) : Prop :=
  (@LineDeriv.mk ℝ (SchwartzMap ℝ ℝ) (SchwartzMap ℝ ℝ) LineDeriv.lineDerivOp).lineDerivOp z.v (z.f + z.f) = (@LineDeriv.mk ℝ (SchwartzMap ℝ ℝ) (SchwartzMap ℝ ℝ) LineDeriv.lineDerivOp).lineDerivOp z.v z.f + (@LineDeriv.mk ℝ (SchwartzMap ℝ ℝ) (SchwartzMap ℝ ℝ) LineDeriv.lineDerivOp).lineDerivOp z.v z.f
end
section
structure JBLiftedFlowTimeOf (E : Type) [TopologicalSpace E] where
  f : Flow ℝ E
  g : CircleDeg1Lift
  t : ℝ
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBLiftedFlowTimeFirstOf (z : JBLiftedFlowTimeOf E) : E :=
  Flow.mk z.f z.f.cont' z.f.map_add' z.f.map_zero' (CircleDeg1Lift.mk z.g.toOrderHom z.g.map_add_one' z.t) z.x
noncomputable abbrev JBLiftedFlowTimeSecondOf (z : JBLiftedFlowTimeOf E) : E :=
  z.f (z.g z.t) z.x
noncomputable abbrev JBLiftedFlowTimeTest0Of (z : JBLiftedFlowTimeOf E) : Prop :=
  z.f (CircleDeg1Lift.mk z.g.toOrderHom z.g.map_add_one' (z.t+1)) z.x = z.f (z.g z.t) (z.f 1 z.x)
end
section
structure JBGeneratedContinuityOf (E : Type) [TopologicalSpace E] where
  f : Topology.ContinuousMapGeneratedBy (fun _ : Unit => E) E E
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBGeneratedContinuityFirstOf (z : JBGeneratedContinuityOf E) : E :=
  (ContinuousGeneratedByCat.Hom.mk (Y := ContinuousGeneratedByCat.of (X := fun _ : Unit => E) E) (Z := ContinuousGeneratedByCat.of (X := fun _ : Unit => E) E) (Topology.ContinuousMapGeneratedBy.mk (X := fun _ : Unit => E) z.f z.f.prop)).hom z.x
noncomputable abbrev JBGeneratedContinuitySecondOf (z : JBGeneratedContinuityOf E) : E :=
  z.f z.x
noncomputable abbrev JBGeneratedContinuityTest0Of (z : JBGeneratedContinuityOf E) : Prop :=
  (ContinuousGeneratedByCat.Hom.mk (Y := ContinuousGeneratedByCat.of (X := fun _ : Unit => E) E) (Z := ContinuousGeneratedByCat.of (X := fun _ : Unit => E) E) (Topology.ContinuousMapGeneratedBy.mk (X := fun _ : Unit => E) z.f z.f.prop)).hom ((ContinuousGeneratedByCat.Hom.mk (Y := ContinuousGeneratedByCat.of (X := fun _ : Unit => E) E) (Z := ContinuousGeneratedByCat.of (X := fun _ : Unit => E) E) (Topology.ContinuousMapGeneratedBy.mk (X := fun _ : Unit => E) z.f z.f.prop)).hom z.x) = z.f (z.f z.x)
end
section
structure JBUnitalStarNormOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  a : ℂ
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBUnitalStarNormFirstOf (z : JBUnitalStarNormOf E) : E :=
  @norm ℂ (CStarAlgebra.mk : CStarAlgebra ℂ).toNorm z.a • z.x
noncomputable abbrev JBUnitalStarNormSecondOf (z : JBUnitalStarNormOf E) : E :=
  @norm ℂ (CommCStarAlgebra.mk : CommCStarAlgebra ℂ).toNorm z.a • z.x
noncomputable abbrev JBUnitalStarNormTest0Of (z : JBUnitalStarNormOf E) : Prop :=
  @norm ℂ (CommCStarAlgebra.mk : CommCStarAlgebra ℂ).toNorm (star z.a * z.a) = ‖z.a‖ * ‖z.a‖
end
section
structure JBNonunitalStarNormOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  a : ℂ
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBNonunitalStarNormFirstOf (z : JBNonunitalStarNormOf E) : E :=
  @norm ℂ (NonUnitalCStarAlgebra.mk : NonUnitalCStarAlgebra ℂ).toNorm z.a • z.x
noncomputable abbrev JBNonunitalStarNormSecondOf (z : JBNonunitalStarNormOf E) : E :=
  @norm ℂ (NonUnitalCommCStarAlgebra.mk : NonUnitalCommCStarAlgebra ℂ).toNorm z.a • z.x
noncomputable abbrev JBNonunitalStarNormTest0Of (z : JBNonunitalStarNormOf E) : Prop :=
  @norm ℂ (NonUnitalCommCStarAlgebra.mk : NonUnitalCommCStarAlgebra ℂ).toNorm (star z.a * z.a) = ‖z.a‖ * ‖z.a‖
end
section
structure JBCompleteRealModelsOf (E : Type) [TopologicalSpace E] where
  r : ℝ
  f : ContinuousMap ℝ E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBCompleteRealModelsFirstOf (z : JBCompleteRealModelsOf E) : E :=
  z.f (@dist ℝ (TopologicalSpace.UpgradedIsCompletelyMetrizableSpace.mk : TopologicalSpace.UpgradedIsCompletelyMetrizableSpace ℝ).toMetricSpace.toDist z.r 0)
noncomputable abbrev JBCompleteRealModelsSecondOf (z : JBCompleteRealModelsOf E) : E :=
  z.f (@dist ℝ (TopologicalSpace.UpgradedIsCompletelyPseudoMetrizableSpace.mk : TopologicalSpace.UpgradedIsCompletelyPseudoMetrizableSpace ℝ).toPseudoMetricSpace.toDist z.r 0)
noncomputable abbrev JBCompleteRealModelsTest0Of (z : JBCompleteRealModelsOf E) : Prop :=
  @Measurable ℝ ℝ (UpgradedStandardBorel.mk : UpgradedStandardBorel ℝ).toMeasurableSpace (UpgradedStandardBorel.mk : UpgradedStandardBorel ℝ).toMeasurableSpace (fun r => @norm ℝ (DenselyNormedField.mk DenselyNormedField.lt_norm_lt : DenselyNormedField ℝ).toNormedField.toNorm (r - z.r))
end
section
structure JBSchauderReconstructionOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  L : SummationFilter ℕ
  b : GeneralSchauderBasis ℕ ℝ E L
  d : SchauderBasis.RankOneDecomposition ℝ E
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBSchauderReconstructionPointOf (z : JBSchauderReconstructionOf E) : E :=
  z.x
noncomputable abbrev JBSchauderReconstructionTest0Of (z : JBSchauderReconstructionOf E) : Prop :=
  HasSum (fun i => (GeneralSchauderBasis.mk (L := SummationFilter.mk z.L.filter) z.b.basis z.b.coord z.b.ortho z.b.expansion).coord i z.x • z.b.basis i) z.x (SummationFilter.mk z.L.filter)
noncomputable abbrev JBSchauderReconstructionTest1Of (z : JBSchauderReconstructionOf E) : Prop :=
  Filter.Tendsto (fun n => (SchauderBasis.RankOneDecomposition.mk z.d.P z.d.e z.d.proj_zero z.d.finrank_range z.d.proj_comp z.d.proj_tendsto z.d.e_mem_range z.d.e_ne_zero).P n z.x) Filter.atTop (nhds z.x)
end
section
structure JBModuleNeighborhoodsOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  b : ModuleFilterBasis ℝ E
  r : RingFilterBasis ℝ
  u : Set E
  v : Set ℝ
  hu : u ∈ b.sets
  hv : v ∈ r.sets
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBModuleNeighborhoodsPointOf (z : JBModuleNeighborhoodsOf E) : E :=
  z.x
noncomputable abbrev JBModuleNeighborhoodsTest0Of (z : JBModuleNeighborhoodsOf E) : Prop :=
  z.u ∈ (ModuleFilterBasis.mk (AddGroupFilterBasis.mk z.b.toFilterBasis z.b.zero' z.b.add' z.b.neg' z.b.conj') z.b.smul' z.b.smul_left' z.b.smul_right').sets ∧ (∀ᶠ a : ℝ in nhds 0, a • z.x ∈ z.u)
noncomputable abbrev JBModuleNeighborhoodsTest1Of (z : JBModuleNeighborhoodsOf E) : Prop :=
  z.v ∈ (@RingFilterBasis.mk ℝ _ z.r.toAddGroupFilterBasis z.r.mul' z.r.mul_left' z.r.mul_right').sets ∧ (0 : ℝ) ∈ z.v
end
section
structure JBGroupNeighborhoodsOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  b : GroupFilterBasis (Multiplicative E)
  u : Set (Multiplicative E)
  h : u ∈ b.sets
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBGroupNeighborhoodsPointOf (z : JBGroupNeighborhoodsOf E) : E :=
  z.x
noncomputable abbrev JBGroupNeighborhoodsTest0Of (z : JBGroupNeighborhoodsOf E) : Prop :=
  z.u ∈ (GroupFilterBasis.mk z.b.toFilterBasis z.b.one' z.b.mul' z.b.inv' z.b.conj').sets ∧ (1 : Multiplicative E) ∈ z.u
noncomputable abbrev JBGroupNeighborhoodsTest1Of (z : JBGroupNeighborhoodsOf E) : Prop :=
  ∃ v ∈ (GroupFilterBasis.mk z.b.toFilterBasis z.b.one' z.b.mul' z.b.inv' z.b.conj').sets, v ⊆ (fun x => x⁻¹) ⁻¹' z.u
end
section
structure JBFiniteSpaceTopologiesOf (E : Type) [TopologicalSpace E] where
  x : E
  f : Fin 2 → E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBFiniteSpaceTopologiesPointOf (z : JBFiniteSpaceTopologiesOf E) : E :=
  z.x
noncomputable abbrev JBFiniteSpaceTopologiesTest0Of (z : JBFiniteSpaceTopologiesOf E) : Prop :=
  @Continuous (Fin 2) E (FinTopCat.mk (TopCat.of (Fin 2))).toTop.str _ z.f ∧ @Continuous (Fin 2) E (AlexDisc.mk (TopCat.of (Fin 2))).toTopCat.str _ z.f
noncomputable abbrev JBFiniteSpaceTopologiesTest1Of (z : JBFiniteSpaceTopologiesOf E) : Prop :=
  @Continuous (Fin 2) E (CompHausLike.mk (P := fun _ => True) (TopCat.of (Fin 2)) trivial).toTop.str _ z.f ∧ @Continuous (Fin 2) E (Sequential.mk (TopCat.of (Fin 2))).toTop.str _ z.f ∧ @Continuous (Fin 2) E (CompactlyGenerated.mk.{0,0} (TopCat.of (Fin 2))).toTop.str _ z.f
end
section PointedGaloisMapValue
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3343QData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : GaloisCategory C]
  F : C ⥤ FintypeCat.{0}
  A : PreGaloisCategory.PointedGaloisObject F
  B : PreGaloisCategory.PointedGaloisObject F
  t : PreGaloisCategory.PointedGaloisObject.Hom A B
abbrev JFNewCat3343QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3343QData C
open Classical in
noncomputable abbrev JFNewCat3343QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3343QInputOf C) : Prop := letI := S.h; let A := PreGaloisCategory.PointedGaloisObject.mk (F := S.F) S.A.obj S.A.pt S.A.isGalois; let f := PreGaloisCategory.PointedGaloisObject.Hom.mk (A := A) (B := S.B) S.t.val S.t.comp; S.F.map f.val A.pt = S.B.pt
end PointedGaloisMapValue
section SitePointNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3344QData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  A : GrothendieckTopology.Point.{0} J
  B : GrothendieckTopology.Point.{0} J
  t : GrothendieckTopology.Point.Hom A B
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFNewCat3344QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3344QData C
open Classical in
noncomputable abbrev JFNewCat3344QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3344QInputOf C) : Prop := let A := GrothendieckTopology.Point.mk (J := S.J) S.A.fiber S.A.isCofiltered S.A.initiallySmall S.A.jointly_surjective; let t := GrothendieckTopology.Point.Hom.mk (Φ₁ := A) (Φ₂ := S.B) S.t.hom; S.B.fiber.map S.f ≫ t.hom.app S.Y = t.hom.app S.X ≫ A.fiber.map S.f
end SitePointNaturality
section SitePullbackBoundary
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3345QData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  [h : HasWeakSheafify J (Type 0)]
  t : J.MayerVietorisSquare
abbrev JFNewCat3345QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3345QData C
open Classical in
noncomputable abbrev JFNewCat3345QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3345QInputOf C) : (letI := S.h; S.t.X₁ ⟶ S.t.X₄) := letI := S.h; let t := GrothendieckTopology.MayerVietorisSquare.mk (J := S.J) S.t.toSquare S.t.mono_f₁₃ S.t.isPushout; t.f₁₂ ≫ t.f₂₄
open Classical in
noncomputable abbrev JFNewCat3345QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3345QInputOf C) : (letI := S.h; S.t.X₁ ⟶ S.t.X₄) := letI := S.h; S.t.f₁₃ ≫ S.t.f₃₄
end SitePullbackBoundary
section DenseHypercoverFactorization
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3346QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : D ⥤ C
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  X : C
  A : D
  B : D
  f : F.obj A ⟶ X
  g : B ⟶ A
  t : Functor.OneHypercoverDenseData.{0} F K J X
  r : t.SieveStruct f g
abbrev JFNewCat3346QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3346QData C
open Classical in
noncomputable abbrev JFNewCat3346QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3346QInputOf C) : (letI := S.d; S.F.obj S.B ⟶ S.X) := letI := S.d; let p := Functor.PreOneHypercoverDenseData.mk (F := S.F) (S := S.X) S.t.I₀ S.t.X S.t.f S.t.I₁ S.t.Y S.t.p₁ S.t.p₂ S.t.w; let t := Functor.OneHypercoverDenseData.mk (J := S.J) (J₀ := S.K) p S.t.mem₀ S.t.mem₁₀; let r := Functor.OneHypercoverDenseData.SieveStruct.mk (data := t) (f := S.f) (g := S.g) S.r.i₀ S.r.q S.r.fac; r.q ≫ t.f r.i₀
open Classical in
noncomputable abbrev JFNewCat3346QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3346QInputOf C) : (letI := S.d; S.F.obj S.B ⟶ S.X) := letI := S.d; S.F.map S.g ≫ S.f
end DenseHypercoverFactorization
section FormalCoproductMapComposition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3347QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : FormalCoproduct.{0} C
  Y : FormalCoproduct.{0} C
  Z : FormalCoproduct.{0} C
  f : X ⟶ Y
  g : Y ⟶ Z
  i : X.I
abbrev JFNewCat3347QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3347QData C
open Classical in
noncomputable abbrev JFNewCat3347QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3347QInputOf C) : S.X.obj S.i ⟶ S.Z.obj (S.g.f (S.f.f S.i)) := let f : S.X ⟶ S.Y := FormalCoproduct.Hom.mk (X := S.X) (Y := S.Y) S.f.f S.f.φ; (f ≫ S.g).φ S.i
open Classical in
noncomputable abbrev JFNewCat3347QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3347QInputOf C) : S.X.obj S.i ⟶ S.Z.obj (S.g.f (S.f.f S.i)) := S.f.φ S.i ≫ S.g.φ (S.f.f S.i)
end FormalCoproductMapComposition
section FunctorPresentationCancellation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3348QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : D ⥤ C
  X : C
  Y : C
  t : F.EffectivePresentation X
  f : X ⟶ Y
  g : X ⟶ Y
  h : t.f ≫ f = t.f ≫ g
abbrev JFNewCat3348QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3348QData C
open Classical in
noncomputable abbrev JFNewCat3348QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3348QInputOf C) : Prop := letI := S.d; let t := Functor.EffectivePresentation.mk (F := S.F) (X := S.X) S.t.p S.t.f S.t.effectiveEpi; t.f ≫ S.f = t.f ≫ S.g ∧ S.f = S.g
end FunctorPresentationCancellation
section ModelLiftingImplication
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3349QData (C : Type) [Leanify.Types.SmallCategory C] where
  [t : HomotopicalAlgebra.ModelCategory C]
  A : C
  B : C
  X : C
  Y : C
  i : A ⟶ B
  p : X ⟶ Y
abbrev JFNewCat3349QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3349QData C
open Classical in
noncomputable abbrev JFNewCat3349QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3349QInputOf C) : Prop := let t := HomotopicalAlgebra.ModelCategory.mk (HomotopicalAlgebra.CategoryWithFibrations.mk S.t.categoryWithFibrations.fibrations) (HomotopicalAlgebra.CategoryWithCofibrations.mk S.t.categoryWithCofibrations.cofibrations) (HomotopicalAlgebra.CategoryWithWeakEquivalences.mk S.t.categoryWithWeakEquivalences.weakEquivalences) S.t.cm1a S.t.cm1b S.t.cm2 S.t.cm3a S.t.cm3b S.t.cm3c S.t.cm4a S.t.cm4b S.t.cm5a S.t.cm5b; letI := t; HomotopicalAlgebra.Cofibration S.i → HomotopicalAlgebra.WeakEquivalence S.i → HomotopicalAlgebra.Fibration S.p → HasLiftingProperty S.i S.p
end ModelLiftingImplication
section CellAttachmentComponent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3350QData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  A : I → C
  B : I → C
  g : ∀ i, A i ⟶ B i
  X : C
  Y : C
  f : X ⟶ Y
  t : HomotopicalAlgebra.AttachCells.{0} g f
  i : t.ι
abbrev JFNewCat3350QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3350QData C
open Classical in
noncomputable abbrev JFNewCat3350QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3350QInputOf C) : S.A (S.t.π S.i) ⟶ S.t.cofan₂.pt := let t := HomotopicalAlgebra.AttachCells.mk (g := S.g) (f := S.f) S.t.ι S.t.π S.t.cofan₁ S.t.cofan₂ S.t.isColimit₁ S.t.isColimit₂ S.t.m S.t.hm S.t.g₁ S.t.g₂ S.t.isPushout; t.cofan₁.inj S.i ≫ t.m
open Classical in
noncomputable abbrev JFNewCat3350QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3350QInputOf C) : S.A (S.t.π S.i) ⟶ S.t.cofan₂.pt := S.g (S.t.π S.i) ≫ S.t.cofan₂.inj S.i
end CellAttachmentComponent
section TransfiniteEndpointMap
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3351QData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [l : LinearOrder J]
  [o : OrderBot J]
  [s : SuccOrder J]
  [w : WellFoundedLT J]
  X : C
  Y : C
  f : X ⟶ Y
  W : MorphismProperty C
  t : W.TransfiniteCompositionOfShape J f
abbrev JFNewCat3351QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3351QData C
open Classical in
noncomputable abbrev JFNewCat3351QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3351QInputOf C) : S.X ⟶ S.Y := letI := S.l; letI := S.o; letI := S.s; letI := S.w; let e := TransfiniteCompositionOfShape.mk (J := S.J) (f := S.f) S.t.F S.t.isoBot S.t.isWellOrderContinuous S.t.incl S.t.isColimit S.t.fac; let t := MorphismProperty.TransfiniteCompositionOfShape.mk (W := S.W) e S.t.map_mem; t.isoBot.inv ≫ t.incl.app ⊥
open Classical in
noncomputable abbrev JFNewCat3351QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3351QInputOf C) : S.X ⟶ S.Y := S.f
end TransfiniteEndpointMap
section RelativeAttachmentSquare
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3352QData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [l : LinearOrder J]
  [o : OrderBot J]
  [s : SuccOrder J]
  [w : WellFoundedLT J]
  X : C
  Y : C
  f : X ⟶ Y
  I : J → Type
  A : ∀ j, I j → C
  B : ∀ j, I j → C
  g : ∀ j i, A j i ⟶ B j i
  t : HomotopicalAlgebra.RelativeCellComplex.{0} g f
  c : t.Cells
abbrev JFNewCat3352QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3352QData C
open Classical in
noncomputable abbrev JFNewCat3352QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3352QInputOf C) : Prop := letI := S.l; letI := S.o; letI := S.s; letI := S.w; let t := HomotopicalAlgebra.RelativeCellComplex.mk (basicCell := S.g) (f := S.f) S.t.toTransfiniteCompositionOfShape S.t.attachCells; let c := HomotopicalAlgebra.RelativeCellComplex.Cells.mk (c := t) S.c.j S.c.hj S.c.k; let r := t.attachCells c.j c.hj; r.cofan₁.inj c.k ≫ r.m = S.g c.j (r.π c.k) ≫ r.cofan₂.inj c.k
end RelativeAttachmentSquare
section AugmentationSection
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3353QData (C : Type) [Leanify.Types.SmallCategory C] where
  A : SimplicialObject.Augmented C
  t : SimplicialObject.Augmented.ExtraDegeneracy A
abbrev JFNewCat3353QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3353QData C
open Classical in
noncomputable abbrev JFNewCat3353QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3353QInputOf C) : S.A.right ⟶ S.A.right := let t := SimplicialObject.Augmented.ExtraDegeneracy.mk (X := S.A) S.t.s' S.t.s S.t.s'_comp_ε S.t.s₀_comp_δ₁ S.t.s_comp_δ₀ S.t.s_comp_δ S.t.s_comp_σ; t.s' ≫ S.A.hom.app (op ⟨0⟩)
open Classical in
noncomputable abbrev JFNewCat3353QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3353QInputOf C) : S.A.right ⟶ S.A.right := 𝟙 _
end AugmentationSection
section SimplicialHomotopyBoundary
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3354QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : SimplicialObject C
  Y : SimplicialObject C
  f : X ⟶ Y
  g : X ⟶ Y
  t : SimplicialObject.Homotopy f g
  n : ℕ
abbrev JFNewCat3354QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3354QData C
open Classical in
noncomputable abbrev JFNewCat3354QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3354QInputOf C) : S.X.obj (op ⟨S.n⟩) ⟶ S.Y.obj (op ⟨S.n⟩) := let t := SimplicialObject.Homotopy.mk (f := S.f) (g := S.g) S.t.h S.t.h_zero_comp_δ_zero S.t.h_last_comp_δ_last S.t.h_succ_comp_δ_castSucc_of_lt S.t.h_succ_comp_δ_castSucc_succ S.t.h_castSucc_comp_δ_succ_of_lt S.t.h_comp_σ_castSucc_of_le S.t.h_comp_σ_succ_of_lt; t.h (0 : Fin (S.n+1)) ≫ S.Y.δ 0
open Classical in
noncomputable abbrev JFNewCat3354QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3354QInputOf C) : S.X.obj (op ⟨S.n⟩) ⟶ S.Y.obj (op ⟨S.n⟩) := S.g.app (op ⟨S.n⟩)
end SimplicialHomotopyBoundary
section LeftMonoidalActionComposite
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3355QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [t : MonoidalCategory.MonoidalLeftAction C D]
  X : C
  Y : C
  U : D
  V : D
  f : X ⟶ Y
  g : U ⟶ V
abbrev JFNewCat3355QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3355QData C
open Classical in
noncomputable abbrev JFNewCat3355QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3355QInputOf C) : Prop := letI := S.m; letI := S.d; let r := MonoidalCategory.MonoidalLeftActionStruct.mk (C := C) (D := S.D) S.t.actionObj S.t.actionHomLeft S.t.actionHomRight S.t.actionHom S.t.actionAssocIso S.t.actionUnitIso; let t := MonoidalCategory.MonoidalLeftAction.mk (toMonoidalLeftActionStruct := r) S.t.actionHom_def S.t.actionHomRight_id S.t.id_actionHomLeft S.t.actionHom_comp S.t.actionAssocIso_hom_naturality S.t.actionUnitIso_hom_naturality S.t.whiskerLeft_actionHomLeft S.t.whiskerRight_actionHomLeft S.t.associator_actionHom S.t.leftUnitor_actionHom S.t.rightUnitor_actionHom; t.actionHom S.f S.g = t.actionHomLeft S.f S.U ≫ t.actionHomRight S.Y S.g
end LeftMonoidalActionComposite
section RightMonoidalActionComposite
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3356QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [t : MonoidalCategory.MonoidalRightAction C D]
  X : C
  Y : C
  U : D
  V : D
  f : X ⟶ Y
  g : U ⟶ V
abbrev JFNewCat3356QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3356QData C
open Classical in
noncomputable abbrev JFNewCat3356QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3356QInputOf C) : Prop := letI := S.m; letI := S.d; let r := MonoidalCategory.MonoidalRightActionStruct.mk (C := C) (D := S.D) S.t.actionObj S.t.actionHomRight S.t.actionHomLeft S.t.actionHom S.t.actionAssocIso S.t.actionUnitIso; let t := MonoidalCategory.MonoidalRightAction.mk (toMonoidalRightActionStruct := r) S.t.actionHom_def S.t.actionHomRight_id S.t.id_actionHomLeft S.t.actionHom_comp S.t.actionAssocIso_hom_naturality S.t.actionUnitIso_hom_naturality S.t.actionHomRight_whiskerRight S.t.whiskerRight_actionHomLeft S.t.actionHom_associator S.t.actionHom_leftUnitor S.t.actionHom_rightUnitor; t.actionHom S.g S.f = t.actionHomLeft S.g S.X ≫ t.actionHomRight S.V S.f
end RightMonoidalActionComposite
section LeftLinearFunctorComparison
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3357QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  [u : MonoidalCategory.MonoidalLeftAction C D]
  [v : MonoidalCategory.MonoidalLeftAction C E]
  F : D ⥤ E
  [t : F.LeftLinear C]
  X : C
  Y : D
abbrev JFNewCat3357QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3357QData C
open Classical in
noncomputable abbrev JFNewCat3357QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3357QInputOf C) : Prop := letI := S.m; letI := S.d; letI := S.e; letI := S.u; letI := S.v; let l := Functor.LaxLeftLinear.mk (F := S.F) (C := C) S.t.μₗ S.t.μₗ_naturality_left S.t.μₗ_naturality_right S.t.μₗ_associativity S.t.μₗ_unitality; let o := Functor.OplaxLeftLinear.mk (F := S.F) (C := C) S.t.δₗ S.t.δₗ_naturality_left S.t.δₗ_naturality_right S.t.δₗ_associativity S.t.δₗ_unitality_inv; let t := Functor.LeftLinear.mk (F := S.F) (C := C) (toLaxLeftLinear := l) (toOplaxLeftLinear := o) S.t.μₗ_comp_δₗ S.t.δₗ_comp_μₗ; t.μₗ S.X S.Y ≫ t.δₗ S.X S.Y = 𝟙 _
end LeftLinearFunctorComparison
section RightLinearFunctorComparison
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3358QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  [u : MonoidalCategory.MonoidalRightAction C D]
  [v : MonoidalCategory.MonoidalRightAction C E]
  F : D ⥤ E
  [t : F.RightLinear C]
  X : C
  Y : D
abbrev JFNewCat3358QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3358QData C
open Classical in
noncomputable abbrev JFNewCat3358QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3358QInputOf C) : Prop := letI := S.m; letI := S.d; letI := S.e; letI := S.u; letI := S.v; let l := Functor.LaxRightLinear.mk (F := S.F) (C := C) S.t.μᵣ S.t.μᵣ_naturality_right S.t.μᵣ_naturality_left S.t.μᵣ_associativity S.t.μᵣ_unitality; let o := Functor.OplaxRightLinear.mk (F := S.F) (C := C) S.t.δᵣ S.t.δᵣ_naturality_right S.t.δᵣ_naturality_left S.t.δᵣ_associativity S.t.δᵣ_unitality_inv; let t := Functor.RightLinear.mk (F := S.F) (C := C) (toLaxRightLinear := l) (toOplaxRightLinear := o) S.t.μᵣ_comp_δᵣ S.t.δᵣ_comp_μᵣ; t.μᵣ S.Y S.X ≫ t.δᵣ S.Y S.X = 𝟙 _
end RightLinearFunctorComparison
section RigidDualTriangle
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3359QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [t : RigidCategory C]
  X : C
abbrev JFNewCat3359QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3359QData C
open Classical in
noncomputable abbrev JFNewCat3359QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3359QInputOf C) : Prop := letI := S.m; let l := LeftRigidCategory.mk (C := C) (leftDual := fun X => HasLeftDual.mk (Y := X) (S.t.leftDual X).leftDual («exact» := (S.t.leftDual X).exact)); let r := RightRigidCategory.mk (C := C) (rightDual := fun X => HasRightDual.mk (X := X) (S.t.rightDual X).rightDual («exact» := (S.t.rightDual X).exact)); let t := RigidCategory.mk (toRightRigidCategory := r) (toLeftRigidCategory := l); let a := (t.leftDual S.X).exact; let b := (t.rightDual S.X).exact; MonoidalCategoryStruct.whiskerLeft S.X a.coevaluation' ≫ (MonoidalCategoryStruct.associator _ _ _).inv ≫ MonoidalCategoryStruct.whiskerRight a.evaluation' S.X = (MonoidalCategoryStruct.rightUnitor S.X).hom ≫ (MonoidalCategoryStruct.leftUnitor S.X).inv ∧ MonoidalCategoryStruct.whiskerRight b.coevaluation' S.X ≫ (MonoidalCategoryStruct.associator _ _ _).hom ≫ MonoidalCategoryStruct.whiskerLeft S.X b.evaluation' = (MonoidalCategoryStruct.leftUnitor S.X).hom ≫ (MonoidalCategoryStruct.rightUnitor S.X).inv
end RigidDualTriangle

section
structure JBSubshiftPatternOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  p : SymbolicDynamics.FullShift.Pattern (Fin 2) ℤ
  s : SymbolicDynamics.FullShift.Subshift (Fin 2) ℤ
  t : SymbolicDynamics.FullShift.MulSubshift (Fin 2) (Multiplicative ℤ)
  hs : p.config ∈ s.carrier
  ht : (fun i : Multiplicative ℤ => p.config i.toAdd) ∈ t.carrier
  n : ℤ
  g : Fin 2 → E
  x : E
  hx : g (p.config n) = x
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBSubshiftPatternPointOf (z : JBSubshiftPatternOf E) : E :=
  z.x
noncomputable abbrev JBSubshiftPatternTest0Of (z : JBSubshiftPatternOf E) : Prop :=
  SymbolicDynamics.FullShift.shift z.n (SymbolicDynamics.FullShift.Pattern.mk z.p.config z.p.support z.p.condition).config ∈ (SymbolicDynamics.FullShift.Subshift.mk z.s.carrier z.s.isClosed z.s.mapsTo).carrier
noncomputable abbrev JBSubshiftPatternTest1Of (z : JBSubshiftPatternOf E) : Prop :=
  SymbolicDynamics.FullShift.mulShift (Multiplicative.ofAdd z.n) (fun i => z.p.config i.toAdd) ∈ (SymbolicDynamics.FullShift.MulSubshift.mk z.t.carrier z.t.isClosed z.t.mapsTo).carrier
end
section
structure JBRestrictionLocalityOf (E : Type) [TopologicalSpace E] where
  p : TopCat.LocalPredicate (X := TopCat.of E) (fun _ => E)
  u : TopologicalSpace.Opens E
  f : u → E
  h : p.pred (U := u) f
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBRestrictionLocalityPointOf (z : JBRestrictionLocalityOf E) : E :=
  z.x
noncomputable abbrev JBRestrictionLocalityTest0Of (z : JBRestrictionLocalityOf E) : Prop :=
  ∀ (v : TopologicalSpace.Opens E) (i : Quiver.Hom v z.u), (TopCat.PrelocalPredicate.mk (X := TopCat.of E) (T := fun _ => E) z.p.pred z.p.res).pred (U := v) (fun x => z.f ⟨x.1,i.le x.2⟩)
noncomputable abbrev JBRestrictionLocalityTest1Of (z : JBRestrictionLocalityOf E) : Prop :=
  (TopCat.LocalPredicate.mk (TopCat.PrelocalPredicate.mk (X := TopCat.of E) (T := fun _ => E) z.p.pred z.p.res) z.p.locality).pred (U := z.u) z.f
end
section
structure JBTestSupportClassOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  u : TopologicalSpace.Opens E
  f : TestFunction u E 1
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBTestSupportClassFirstOf (z : JBTestSupportClassOf E) : E :=
  TestFunction.mk (Ω := z.u) (n := 1) z.f z.f.contDiff' z.f.hasCompactSupport' z.f.tsupport_subset' z.x
noncomputable abbrev JBTestSupportClassSecondOf (z : JBTestSupportClassOf E) : E :=
  z.f z.x
noncomputable abbrev JBTestSupportClassTest0Of (z : JBTestSupportClassOf E) : Prop :=
  HasCompactSupport ((TestFunctionClass.mk (B := TestFunction z.u E 1) (Ω := z.u) (n := 1) (fun f => f.contDiff') (fun f => f.hasCompactSupport') (fun f => f.tsupport_subset') : TestFunctionClass (TestFunction z.u E 1) z.u E 1).toDFunLike.coe z.f)
end
section
structure JBCompactSupportClassOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  K : TopologicalSpace.Compacts E
  f : ContDiffMapSupportedIn E E 1 K
  x : E
  h : x ∉ (K : Set E)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBCompactSupportClassFirstOf (z : JBCompactSupportClassOf E) : E :=
  ContDiffMapSupportedIn.mk (K := z.K) (n := 1) z.f z.f.contDiff' z.f.zero_on_compl' z.x
noncomputable abbrev JBCompactSupportClassSecondOf (z : JBCompactSupportClassOf E) : E :=
  (ContDiffMapSupportedInClass.mk (B := ContDiffMapSupportedIn E E 1 z.K) (K := z.K) (n := 1) (fun f => f.contDiff') (fun f => f.zero_on_compl') : ContDiffMapSupportedInClass (ContDiffMapSupportedIn E E 1 z.K) E E 1 z.K).toDFunLike.coe z.f z.x
noncomputable abbrev JBCompactSupportClassTest0Of (z : JBCompactSupportClassOf E) : Prop :=
  ContDiffMapSupportedIn.mk (K := z.K) (n := 1) z.f z.f.contDiff' z.f.zero_on_compl' z.x = 0
end
section
structure JBSmoothCoverOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : ModelWithCorners ℝ ℝ ℝ
  s : Set ℝ
  p : SmoothPartitionOfUnity ℕ I ℝ s
  b : SmoothBumpCovering ℕ I ℝ s
  i : ℕ
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBSmoothCoverPointOf (z : JBSmoothCoverOf E) : E :=
  z.x
noncomputable abbrev JBSmoothCoverTest0Of (z : JBSmoothCoverOf E) : Prop :=
  (∑ᶠ i, (SmoothPartitionOfUnity.mk (I := z.I) (s := z.s) z.p.toFun z.p.locallyFinite' z.p.nonneg' z.p.sum_eq_one' z.p.sum_le_one').toFun i ((SmoothBumpCovering.mk (I := z.I) (s := z.s) z.b.c z.b.toFun z.b.c_mem' z.b.locallyFinite' z.b.eventuallyEq_one').c z.i)) = 1
noncomputable abbrev JBSmoothCoverTest1Of (z : JBSmoothCoverOf E) : Prop :=
  SmoothBumpFunction.mk (I := z.I) (c := z.b.c z.i) (z.b.toFun z.i).toContDiffBump (z.b.toFun z.i).closedBall_subset (z.b.c z.i) • z.x = z.x
end
section
structure JBSmoothBumpBaseOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  b : ContDiffBumpBase E
  r : ℝ
  hr : 1 < r
  x : E
  h : ‖x‖ ≤ 1
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBSmoothBumpBasePointOf (z : JBSmoothBumpBaseOf E) : E :=
  z.x
noncomputable abbrev JBSmoothBumpBaseTest0Of (z : JBSmoothBumpBaseOf E) : Prop :=
  (ContDiffBumpBase.mk z.b.toFun z.b.mem_Icc z.b.symmetric z.b.smooth z.b.eq_one z.b.support).toFun z.r (-z.x) = z.b.toFun z.r z.x
noncomputable abbrev JBSmoothBumpBaseTest1Of (z : JBSmoothBumpBaseOf E) : Prop :=
  (ContDiffBumpBase.mk z.b.toFun z.b.mem_Icc z.b.symmetric z.b.smooth z.b.eq_one z.b.support).toFun z.r z.x = 1
end
section
structure JBTrivialMetricOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : ModelWithCorners ℝ ℝ ℝ
  g : Bundle.ContMDiffRiemannianMetric I 1 E (Bundle.Trivial ℝ E)
  b : ℝ
  x : E
  y : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBTrivialMetricPointOf (z : JBTrivialMetricOf E) : E :=
  z.x
noncomputable abbrev JBTrivialMetricTest0Of (z : JBTrivialMetricOf E) : Prop :=
  (Bundle.ContMDiffRiemannianMetric.mk (IB := z.I) (n := 1) (F := E) (E := Bundle.Trivial ℝ E) z.g.inner z.g.symm z.g.pos z.g.isVonNBounded z.g.contMDiff).inner z.b z.x z.y = (Bundle.ContinuousRiemannianMetric.mk (F := E) (E := Bundle.Trivial ℝ E) z.g.inner z.g.symm z.g.pos z.g.isVonNBounded z.g.toContinuousRiemannianMetric.continuous).inner z.b z.y z.x
noncomputable abbrev JBTrivialMetricTest1Of (z : JBTrivialMetricOf E) : Prop :=
  z.x ≠ 0 → 0 < (Bundle.RiemannianMetric.mk (E := Bundle.Trivial ℝ E) z.g.inner z.g.symm z.g.pos z.g.toRiemannianMetric.continuousAt z.g.isVonNBounded).inner z.b z.x z.x
end
section
structure JBRingedAssemblyOf (E : Type) [TopologicalSpace E] where
  X : AlgebraicGeometry.LocallyRingedSpace.{0}
  f : AlgebraicGeometry.LocallyRingedSpace.Hom X X
  a : X.carrier
  g : ContinuousMap X.carrier E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBRingedAssemblyFirstOf (z : JBRingedAssemblyOf E) : E :=
  z.g ((AlgebraicGeometry.LocallyRingedSpace.Hom.mk (X := AlgebraicGeometry.LocallyRingedSpace.mk (AlgebraicGeometry.SheafedSpace.mk (AlgebraicGeometry.PresheafedSpace.mk z.X.carrier z.X.presheaf) z.X.IsSheaf) z.X.isLocalRing) (Y := z.X) (AlgebraicGeometry.PresheafedSpace.Hom.mk (X := AlgebraicGeometry.PresheafedSpace.mk z.X.carrier z.X.presheaf) (Y := z.X.toPresheafedSpace) z.f.base z.f.c) z.f.prop).base z.a)
noncomputable abbrev JBRingedAssemblySecondOf (z : JBRingedAssemblyOf E) : E :=
  z.g (z.f.base z.a)
noncomputable abbrev JBRingedAssemblyTest0Of (z : JBRingedAssemblyOf E) : Prop :=
  IsLocalHom (((AlgebraicGeometry.LocallyRingedSpace.Hom.mk (X := AlgebraicGeometry.LocallyRingedSpace.mk (AlgebraicGeometry.SheafedSpace.mk (AlgebraicGeometry.PresheafedSpace.mk z.X.carrier z.X.presheaf) z.X.IsSheaf) z.X.isLocalRing) (Y := z.X) (AlgebraicGeometry.PresheafedSpace.Hom.mk (X := AlgebraicGeometry.PresheafedSpace.mk z.X.carrier z.X.presheaf) (Y := z.X.toPresheafedSpace) z.f.base z.f.c) z.f.prop).toHom.stalkMap z.a).hom)
end
section MonadicRightAdjointNaturalityComponent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3360QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  R : D ⥤ C
  t : MonadicRightAdjoint R
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFNewCat3360QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3360QData C
open Classical in
noncomputable abbrev JFNewCat3360QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3360QInputOf C) : (letI := S.d; S.X ⟶ S.R.obj (S.t.L.obj S.Y)) := letI := S.d; let t := MonadicRightAdjoint.mk (R := S.R) S.t.L S.t.adj S.t.eqv; S.f ≫ t.adj.unit.app S.Y
open Classical in
noncomputable abbrev JFNewCat3360QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3360QInputOf C) : (letI := S.d; S.X ⟶ S.R.obj (S.t.L.obj S.Y)) := letI := S.d; S.t.adj.unit.app S.X ≫ S.R.map (S.t.L.map S.f)
end MonadicRightAdjointNaturalityComponent
section ComonadicLeftAdjointNaturalityComponent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3361QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  L : D ⥤ C
  t : ComonadicLeftAdjoint L
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFNewCat3361QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3361QData C
open Classical in
noncomputable abbrev JFNewCat3361QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3361QInputOf C) : (letI := S.d; S.L.obj (S.t.R.obj S.X) ⟶ S.Y) := letI := S.d; let t := ComonadicLeftAdjoint.mk (L := S.L) S.t.R S.t.adj S.t.eqv; S.L.map (t.R.map S.f) ≫ t.adj.counit.app S.Y
open Classical in
noncomputable abbrev JFNewCat3361QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3361QInputOf C) : (letI := S.d; S.L.obj (S.t.R.obj S.X) ⟶ S.Y) := letI := S.d; S.t.adj.counit.app S.X ≫ S.f
end ComonadicLeftAdjointNaturalityComponent
section ReflectiveNaturalityComponent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3362QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  R : D ⥤ C
  t : Reflective R
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFNewCat3362QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3362QData C
open Classical in
noncomputable abbrev JFNewCat3362QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3362QInputOf C) : (letI := S.d; S.X ⟶ S.R.obj (S.t.L.obj S.Y)) := letI := S.d; let t := Reflective.mk (R := S.R) (toFull := S.t.toFull) (toFaithful := S.t.toFaithful) S.t.L S.t.adj; S.f ≫ t.adj.unit.app S.Y
open Classical in
noncomputable abbrev JFNewCat3362QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3362QInputOf C) : (letI := S.d; S.X ⟶ S.R.obj (S.t.L.obj S.Y)) := letI := S.d; S.t.adj.unit.app S.X ≫ S.R.map (S.t.L.map S.f)
end ReflectiveNaturalityComponent
section CoreflectiveNaturalityComponent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3363QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  L : D ⥤ C
  t : Coreflective L
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFNewCat3363QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3363QData C
open Classical in
noncomputable abbrev JFNewCat3363QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3363QInputOf C) : (letI := S.d; S.L.obj (S.t.R.obj S.X) ⟶ S.Y) := letI := S.d; let t := Coreflective.mk (L := S.L) (toFull := S.t.toFull) (toFaithful := S.t.toFaithful) S.t.R S.t.adj; S.L.map (t.R.map S.f) ≫ t.adj.counit.app S.Y
open Classical in
noncomputable abbrev JFNewCat3363QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3363QInputOf C) : (letI := S.d; S.L.obj (S.t.R.obj S.X) ⟶ S.Y) := letI := S.d; S.t.adj.counit.app S.X ≫ S.f
end CoreflectiveNaturalityComponent
section FunctorialArrowFactorization
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3364QData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  t : P.FunctorialFactorizationData Q
  f : Arrow C
abbrev JFNewCat3364QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3364QData C
open Classical in
noncomputable abbrev JFNewCat3364QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3364QInputOf C) : S.f.left ⟶ S.f.right := let t := MorphismProperty.FunctorialFactorizationData.mk (W₁ := S.P) (W₂ := S.Q) S.t.Z S.t.i S.t.p S.t.fac S.t.hi S.t.hp; t.i.app S.f ≫ t.p.app S.f
open Classical in
noncomputable abbrev JFNewCat3364QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3364QInputOf C) : S.f.left ⟶ S.f.right := S.f.hom
end FunctorialArrowFactorization
section StrictLaxUnitCompatibility
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3365QData (C : Type) where
  [c : Bicategory.{0,0} C]
  D : Type
  [d : Bicategory.{0,0} D]
  t : StrictlyUnitaryLaxFunctor C D
  X : C
abbrev JFNewCat3365QInputOf (C : Type) := JFNewCat3365QData C
open Classical in
noncomputable abbrev JFNewCat3365QLawOf {C : Type} (S : JFNewCat3365QInputOf C) : Prop := letI := S.c; letI := S.d; let t := StrictlyUnitaryLaxFunctor.mk S.t.toLaxFunctor S.t.map_id S.t.mapId_eq_eqToHom; t.mapId S.X = eqToHom (t.map_id S.X).symm
end StrictLaxUnitCompatibility
section MonoidalComparisonIso
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3366QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [m : MonoidalCategory C]
  [n : MonoidalCategory D]
  F : C ⥤ D
  X : C
  Y : C
  t : F.CoreMonoidal
abbrev JFNewCat3366QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3366QData C
open Classical in
noncomputable abbrev JFNewCat3366QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3366QInputOf C) : Prop := letI := S.d; letI := S.m; letI := S.n; let t := Functor.CoreMonoidal.mk (F := S.F) S.t.εIso S.t.μIso S.t.μIso_hom_natural_left S.t.μIso_hom_natural_right S.t.associativity S.t.left_unitality S.t.right_unitality; (t.μIso S.X S.Y).hom ≫ (t.μIso S.X S.Y).inv = 𝟙 _
end MonoidalComparisonIso
section BraidedFunctorMapSquare
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3367QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [m : MonoidalCategory C]
  [n : MonoidalCategory D]
  F : C ⥤ D
  X : C
  Y : C
  [b : BraidedCategory C]
  [e : BraidedCategory D]
  t : F.Braided
abbrev JFNewCat3367QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3367QData C
open Classical in
noncomputable abbrev JFNewCat3367QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3367QInputOf C) : Prop := letI := S.d; letI := S.m; letI := S.n; letI := S.b; letI := S.e; let t := Functor.Braided.mk (F := S.F) (toMonoidal := S.t.toMonoidal) S.t.braided; let l := Functor.LaxBraided.mk (F := S.F) (toLaxMonoidal := t.toMonoidal.toLaxMonoidal) t.braided; let r := LaxBraidedFunctor.mk S.F l; r.laxBraided.μ S.X S.Y ≫ S.F.map (S.b.braiding S.X S.Y).hom = (S.e.braiding (S.F.obj S.X) (S.F.obj S.Y)).hom ≫ r.laxBraided.μ S.Y S.X
end BraidedFunctorMapSquare
section FunctorLocalizationLiftIso
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3368QData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Leanify.Types.SmallCategory A]
  B : Type
  [b : Leanify.Types.SmallCategory B]
  W : MorphismProperty A
  L : A ⥤ B
  F : A ⥤ C
  G : B ⥤ C
  t : Localization.Lifting L W F G
abbrev JFNewCat3368QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3368QData C
open Classical in
noncomputable abbrev JFNewCat3368QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3368QInputOf C) : Prop := letI := S.a; letI := S.b; let t := Localization.Lifting.mk (L := S.L) (W := S.W) (F := S.F) (F' := S.G) S.t.iso; t.iso.hom ≫ t.iso.inv = 𝟙 _
end FunctorLocalizationLiftIso
section BifunctorLocalizationLiftIso
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3369QData (C : Type) [Leanify.Types.SmallCategory C] where
  A₁ : Type
  [a₁ : Leanify.Types.SmallCategory A₁]
  B₁ : Type
  [b₁ : Leanify.Types.SmallCategory B₁]
  W₁ : MorphismProperty A₁
  L₁ : A₁ ⥤ B₁
  A₂ : Type
  [a₂ : Leanify.Types.SmallCategory A₂]
  B₂ : Type
  [b₂ : Leanify.Types.SmallCategory B₂]
  W₂ : MorphismProperty A₂
  L₂ : A₂ ⥤ B₂
  F : A₁ ⥤ A₂ ⥤ C
  G : B₁ ⥤ B₂ ⥤ C
  t : Localization.Lifting₂ L₁ L₂ W₁ W₂ F G
abbrev JFNewCat3369QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3369QData C
open Classical in
noncomputable abbrev JFNewCat3369QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3369QInputOf C) : Prop := letI := S.a₁; letI := S.b₁; letI := S.a₂; letI := S.b₂; let t := Localization.Lifting₂.mk (L₁ := S.L₁) (W₁ := S.W₁) (L₂ := S.L₂) (W₂ := S.W₂) (F := S.F) (F' := S.G) S.t.iso; t.iso.hom ≫ t.iso.inv = 𝟙 _
end BifunctorLocalizationLiftIso
section TrifunctorLocalizationLiftIso
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3370QData (C : Type) [Leanify.Types.SmallCategory C] where
  A₁ : Type
  [a₁ : Leanify.Types.SmallCategory A₁]
  B₁ : Type
  [b₁ : Leanify.Types.SmallCategory B₁]
  W₁ : MorphismProperty A₁
  L₁ : A₁ ⥤ B₁
  A₂ : Type
  [a₂ : Leanify.Types.SmallCategory A₂]
  B₂ : Type
  [b₂ : Leanify.Types.SmallCategory B₂]
  W₂ : MorphismProperty A₂
  L₂ : A₂ ⥤ B₂
  A₃ : Type
  [a₃ : Leanify.Types.SmallCategory A₃]
  B₃ : Type
  [b₃ : Leanify.Types.SmallCategory B₃]
  W₃ : MorphismProperty A₃
  L₃ : A₃ ⥤ B₃
  F : A₁ ⥤ A₂ ⥤ A₃ ⥤ C
  G : B₁ ⥤ B₂ ⥤ B₃ ⥤ C
  t : Localization.Lifting₃ L₁ L₂ L₃ W₁ W₂ W₃ F G
abbrev JFNewCat3370QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3370QData C
open Classical in
noncomputable abbrev JFNewCat3370QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3370QInputOf C) : Prop := letI := S.a₁; letI := S.b₁; letI := S.a₂; letI := S.b₂; letI := S.a₃; letI := S.b₃; let t := Localization.Lifting₃.mk (L₁ := S.L₁) (W₁ := S.W₁) (L₂ := S.L₂) (W₂ := S.W₂) (L₃ := S.L₃) (W₃ := S.W₃) (F := S.F) (F' := S.G) S.t.iso; t.iso.hom ≫ t.iso.inv = 𝟙 _
end TrifunctorLocalizationLiftIso
section HomologyBoundaryComparison
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3371QData (C : Type) [Leanify.Types.SmallCategory C] where
  [z : HasZeroMorphisms C]
  I : Type
  c : ComplexShape I
  A : TopPair.HomologyPretheory.{0} C c
  B : TopPair.HomologyPretheory.{0} C c
  t : TopPair.HomologyPretheory.Hom A B
  i : I
  j : I
abbrev JFNewCat3371QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3371QData C
open Classical in
noncomputable abbrev JFNewCat3371QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3371QInputOf C) : Prop := letI := S.z; let A := TopPair.HomologyPretheory.mk (c := S.c) S.A.Hₚ S.A.H S.A.iso S.A.δ S.A.shape_δ; let t := TopPair.HomologyPretheory.Hom.mk (HP := A) (HP' := S.B) S.t.homₚ S.t.hom S.t.iso_comm S.t.w; A.δ S.i S.j ≫ TopPair.proj₂.whiskerLeft (t.hom S.j) = t.homₚ S.i ≫ S.B.δ S.i S.j
end HomologyBoundaryComparison
section TruncatedEdgeCompositionFace
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3372QData (C : Type) where
  X : SSet.Truncated.{0} 2
  x : X.obj (op ⟨⟨0⟩, by decide⟩)
  y : X.obj (op ⟨⟨0⟩, by decide⟩)
  z : X.obj (op ⟨⟨0⟩, by decide⟩)
  f : SSet.Truncated.Edge (X := X) x y
  g : SSet.Truncated.Edge (X := X) y z
  h : SSet.Truncated.Edge (X := X) x z
  t : C → SSet.Truncated.Edge.CompStruct f g h
abbrev JFNewCat3372QInputOf (C : Type) := JFNewCat3372QData C
open Classical in
noncomputable abbrev JFNewCat3372QLawOf {C : Type} (S : JFNewCat3372QInputOf C) : Prop := ∀ i : C, let h := SSet.Truncated.Edge.mk (X := S.X) (x₀ := S.x) (x₁ := S.z) S.h.edge S.h.src_eq S.h.tgt_eq; let r := S.t i; let q := SSet.Truncated.Edge.CompStruct.mk (e₀₁ := S.f) (e₁₂ := S.g) (e₀₂ := h) r.simplex r.d₂ r.d₀ r.d₁; S.X.map (SimplexCategory.Truncated.δ₂ 1).op q.simplex = h.edge
end TruncatedEdgeCompositionFace
section ReedyDegreeIncrease
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3373QData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [p : P.IsMultiplicative]
  [q : Q.IsMultiplicative]
  t : HomotopicalAlgebra.ReedyStructure P Q ℕ
  X : C
  Y : C
  f : X ⟶ Y
  h : Q f
  r : ¬ MorphismProperty.identities C f
abbrev JFNewCat3373QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3373QData C
open Classical in
noncomputable abbrev JFNewCat3373QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3373QInputOf C) : Prop := letI := S.p; letI := S.q; let t := HomotopicalAlgebra.ReedyStructure.mk (W₁ := S.P) (W₂ := S.Q) (α := ℕ) S.t.deg S.t.lt₁ S.t.lt₂ S.t.nonempty_unique; t.deg S.X < t.deg S.Y
end ReedyDegreeIncrease

section
open CategoryTheory
structure JQCancelMonoidConstructionData where
  A : Type
  [m : Monoid A]
  [l : IsLeftCancelMul A]
  [r : IsRightCancelMul A]
  y : A
  z : A
  b : A
  d : A
/-- Multiplicative monoid cancellation diagram. -/
noncomputable abbrev JQCancelMonoidConstructionInput : Type 1 :=
  JQCancelMonoidConstructionData
noncomputable abbrev JQCancelMonoidConstructionLaw0 (x : JQCancelMonoidConstructionInput) : Prop := letI := x.m; letI := x.l; letI := x.r; letI : LeftCancelMonoid x.A := LeftCancelMonoid.mk; letI op1 : CancelMonoid x.A := CancelMonoid.mk; letI op2 : RightCancelMonoid x.A := RightCancelMonoid.mk; @Mul.mul x.A op1.toMul x.b (@Mul.mul x.A op2.toMul x.y x.d) = (x.b * x.z) * x.d ↔ x.y = x.z
end
section
open CategoryTheory
structure JQAddCancelMonoidConstructionData where
  A : Type
  [m : AddMonoid A]
  [l : IsLeftCancelAdd A]
  [r : IsRightCancelAdd A]
  y : A
  z : A
  b : A
  d : A
/-- Additive monoid cancellation diagram. -/
noncomputable abbrev JQAddCancelMonoidConstructionInput : Type 1 :=
  JQAddCancelMonoidConstructionData
noncomputable abbrev JQAddCancelMonoidConstructionLaw0 (x : JQAddCancelMonoidConstructionInput) : Prop := letI := x.m; letI := x.l; letI := x.r; letI : AddLeftCancelMonoid x.A := AddLeftCancelMonoid.mk; letI op1 : AddCancelMonoid x.A := AddCancelMonoid.mk; letI op2 : AddRightCancelMonoid x.A := AddRightCancelMonoid.mk; @Add.add x.A op1.toAdd x.b (@Add.add x.A op2.toAdd x.y x.d) = (x.b + x.z) + x.d ↔ x.y = x.z
end
section
open CategoryTheory
structure JQCancelCommutativeConstructionData where
  A : Type
  [m : CommMonoid A]
  [l : IsLeftCancelMul A]
  y : A
  z : A
  b : A
/-- Multiplicative commutative cancellation diagram. -/
noncomputable abbrev JQCancelCommutativeConstructionInput : Type 1 :=
  JQCancelCommutativeConstructionData
noncomputable abbrev JQCancelCommutativeConstructionLaw0 (x : JQCancelCommutativeConstructionInput) : Prop := letI := x.m; letI := x.l; letI op0 : CancelCommMonoid x.A := CancelCommMonoid.mk; @Mul.mul x.A op0.toMul x.y x.b = x.z * x.b ↔ x.y = x.z
end
section
open CategoryTheory
structure JQAddCancelCommutativeConstructionData where
  A : Type
  [m : AddCommMonoid A]
  [l : IsLeftCancelAdd A]
  y : A
  z : A
  b : A
/-- Additive commutative cancellation diagram. -/
noncomputable abbrev JQAddCancelCommutativeConstructionInput : Type 1 :=
  JQAddCancelCommutativeConstructionData
noncomputable abbrev JQAddCancelCommutativeConstructionLaw0 (x : JQAddCancelCommutativeConstructionInput) : Prop := letI := x.m; letI := x.l; letI op0 : AddCancelCommMonoid x.A := AddCancelCommMonoid.mk; @Add.add x.A op0.toAdd x.y x.b = x.z + x.b ↔ x.y = x.z
end
section
open CategoryTheory
structure JQDoubleNegationConstructionData where
  A : Type
  [m : Mul A]
  [n : Neg A]
  h : ∀ y : A, - -y = y
  l : ∀ y z : A, -y * z = -(y * z)
  r : ∀ y z : A, y * -z = -(y * z)
  y : A
  z : A
/-- Sign distribution diagram. -/
noncomputable abbrev JQDoubleNegationConstructionInput : Type 1 :=
  JQDoubleNegationConstructionData
noncomputable abbrev JQDoubleNegationConstructionLaw0 (x : JQDoubleNegationConstructionInput) : Prop := letI := x.m; letI := x.n; letI : InvolutiveNeg x.A := InvolutiveNeg.mk x.h; letI op1 : HasDistribNeg x.A := HasDistribNeg.mk x.l x.r; (@Neg.neg x.A op1.toNeg x.y) * -x.z = x.y * x.z
end
section
open CategoryTheory
structure JQClosedInverseConstructionData where
  A : Type
  [o : One A]
  [i : Inv A]
  h : ∀ y : A, (y⁻¹)⁻¹ = y
  k : (1 : A)⁻¹ = 1
  y : A
/-- Unit preserving involution diagram. -/
noncomputable abbrev JQClosedInverseConstructionInput : Type 1 :=
  JQClosedInverseConstructionData
noncomputable abbrev JQClosedInverseConstructionLaw0 (x : JQClosedInverseConstructionInput) : Prop := letI := x.o; letI := x.i; letI op0 : InvolutiveInv x.A := InvolutiveInv.mk x.h; letI op1 : InvOneClass x.A := InvOneClass.mk x.k; @Inv.inv x.A op0.toInv x.y = @One.one x.A op1.toOne ↔ x.y = 1
end
section
open CategoryTheory
structure JQZeroNegationConstructionData where
  A : Type
  [o : Zero A]
  [i : Neg A]
  h : ∀ y : A, -(-y) = y
  k : -(0 : A) = 0
  y : A
/-- Zero preserving involution diagram. -/
noncomputable abbrev JQZeroNegationConstructionInput : Type 1 :=
  JQZeroNegationConstructionData
noncomputable abbrev JQZeroNegationConstructionLaw0 (x : JQZeroNegationConstructionInput) : Prop := letI := x.o; letI := x.i; letI op0 : InvolutiveNeg x.A := InvolutiveNeg.mk x.h; letI op1 : NegZeroClass x.A := NegZeroClass.mk x.k; @Neg.neg x.A op0.toNeg x.y = @Zero.zero x.A op1.toZero ↔ x.y = 0
end
section
open CategoryTheory
structure JQAbsorbingSemigroupConstructionData where
  A : Type
  [a : Semigroup A]
  [z : Zero A]
  h : ∀ y : A, 0 * y = 0
  k : ∀ y : A, y * 0 = 0
  y : A
  w : A
  v : A
  t : y * w = 0
/-- Absorbing semigroup diagram. -/
noncomputable abbrev JQAbsorbingSemigroupConstructionInput : Type 1 :=
  JQAbsorbingSemigroupConstructionData
noncomputable abbrev JQAbsorbingSemigroupConstructionLaw0 (x : JQAbsorbingSemigroupConstructionInput) : Prop := letI := x.a; letI := x.z; letI op0 : SemigroupWithZero x.A := SemigroupWithZero.mk x.h x.k; @Mul.mul x.A op0.toMul x.y (x.w * x.v) = 0
end
section
open CategoryTheory
structure JQIntegralPowerAssemblyData where
  A : Type
  [m : Monoid A]
  [i : Inv A]
  [d : Div A]
  p : ℤ → A → A
  h : ∀ a b : A, a / b = a * b⁻¹
  k : ∀ a, p 0 a = 1
  l : ∀ n : ℕ, ∀ a, p (n.succ : ℤ) a = p (n : ℤ) a * a
  t : ∀ n : ℕ, ∀ a, p (Int.negSucc n) a = (p (n.succ : ℤ) a)⁻¹
  u : (1 : A)⁻¹ = 1
  y : A
/-- Unit preserving division monoid diagram. -/
noncomputable abbrev JQIntegralPowerAssemblyInput : Type 1 :=
  JQIntegralPowerAssemblyData
noncomputable abbrev JQIntegralPowerAssemblyLaw0 (x : JQIntegralPowerAssemblyInput) : Prop := letI := x.m; letI := x.i; letI := x.d; letI : ZPow x.A := ZPow.mk x.p; letI : DivInvMonoid x.A := DivInvMonoid.mk x.h x.k x.l x.t; letI op2 : DivInvOneMonoid x.A := DivInvOneMonoid.mk x.u; @Div.div x.A op2.toDiv x.y (x.y ^ (0 : ℤ)) = x.y
end
section
open CategoryTheory
structure JQIntegralMultipleAssemblyData where
  A : Type
  [m : AddMonoid A]
  [i : Neg A]
  [d : Sub A]
  p : ℤ → A → A
  h : ∀ a b : A, a - b = a + -b
  k : ∀ a, p 0 a = 0
  l : ∀ n : ℕ, ∀ a, p (n.succ : ℤ) a = p (n : ℤ) a + a
  t : ∀ n : ℕ, ∀ a, p (Int.negSucc n) a = -(p (n.succ : ℤ) a)
  u : -(0 : A) = 0
  y : A
/-- Zero preserving subtraction monoid diagram. -/
noncomputable abbrev JQIntegralMultipleAssemblyInput : Type 1 :=
  JQIntegralMultipleAssemblyData
noncomputable abbrev JQIntegralMultipleAssemblyLaw0 (x : JQIntegralMultipleAssemblyInput) : Prop := letI := x.m; letI := x.i; letI := x.d; letI : ZSMul x.A := ZSMul.mk x.p; letI : SubNegMonoid x.A := SubNegMonoid.mk x.h x.k x.l x.t; letI op2 : SubNegZeroMonoid x.A := SubNegZeroMonoid.mk x.u; @Sub.sub x.A op2.toSub x.y ((0 : ℤ) • x.y) = x.y
end
section
open CategoryTheory
structure JQCommutativeDivisionAssemblyData where
  A : Type
  [m : DivInvMonoid A]
  i : ∀ y : A, (y⁻¹)⁻¹ = y
  h : ∀ y z : A, (y * z)⁻¹ = z⁻¹ * y⁻¹
  k : ∀ y z : A, y * z = 1 → y⁻¹ = z
  c : ∀ y z : A, y * z = z * y
  y : A
  z : A
/-- Commutative division law diagram. -/
noncomputable abbrev JQCommutativeDivisionAssemblyInput : Type 1 :=
  JQCommutativeDivisionAssemblyData
noncomputable abbrev JQCommutativeDivisionAssemblyLaw0 (x : JQCommutativeDivisionAssemblyInput) : Prop := letI := x.m; letI : DivisionMonoid x.A := DivisionMonoid.mk x.i x.h x.k; letI op1 : DivisionCommMonoid x.A := DivisionCommMonoid.mk x.c; @Inv.inv x.A op1.toInv (x.y * x.z) = x.y⁻¹ * x.z⁻¹
end
section
open CategoryTheory
structure JQCommutativeSubtractionAssemblyData where
  A : Type
  [m : SubNegMonoid A]
  i : ∀ y : A, - -y = y
  h : ∀ y z : A, -(y + z) = -z + -y
  k : ∀ y z : A, y + z = 0 → -y = z
  c : ∀ y z : A, y + z = z + y
  y : A
  z : A
/-- Commutative subtraction law diagram. -/
noncomputable abbrev JQCommutativeSubtractionAssemblyInput : Type 1 :=
  JQCommutativeSubtractionAssemblyData
noncomputable abbrev JQCommutativeSubtractionAssemblyLaw0 (x : JQCommutativeSubtractionAssemblyInput) : Prop := letI := x.m; letI : SubtractionMonoid x.A := SubtractionMonoid.mk x.i x.h x.k; letI op1 : SubtractionCommMonoid x.A := SubtractionCommMonoid.mk x.c; @Neg.neg x.A op1.toNeg (x.y + x.z) = -x.y + -x.z
end
section
open CategoryTheory
structure JQIdempotentAssemblyData where
  A : Type
  [a : Semiring A]
  [s : SemilatticeSup A]
  [b : OrderBot A]
  h : ∀ y z : A, y + z = y ⊔ z
  y : A
  z : A
/-- Idempotent semiring diagram. -/
noncomputable abbrev JQIdempotentAssemblyInput : Type 1 :=
  JQIdempotentAssemblyData
noncomputable abbrev JQIdempotentAssemblyLaw0 (x : JQIdempotentAssemblyInput) : Prop := letI := x.a; letI := x.s; letI := x.b; letI op0 : IdemSemiring x.A := IdemSemiring.mk x.h; @Add.add x.A op0.toAdd (x.y + x.z) x.z = x.y + x.z
end
section
open CategoryTheory
structure JQCommIdempotentAssemblyData where
  A : Type
  [a : CommSemiring A]
  [s : SemilatticeSup A]
  [b : OrderBot A]
  h : ∀ y z : A, y + z = y ⊔ z
  y : A
  z : A
/-- Idempotent commutative semiring diagram. -/
noncomputable abbrev JQCommIdempotentAssemblyInput : Type 1 :=
  JQCommIdempotentAssemblyData
noncomputable abbrev JQCommIdempotentAssemblyLaw0 (x : JQCommIdempotentAssemblyInput) : Prop := letI := x.a; letI := x.s; letI := x.b; letI op0 : IdemCommSemiring x.A := IdemCommSemiring.mk x.h; @Add.add x.A op0.toAdd (x.y + x.z) x.z = x.y + x.z
end
section
open CategoryTheory
structure JQLeftPreLieScalarAssemblyData where
  R : Type
  A : Type
  [r : CommRing R]
  [a : NonUnitalNonAssocRing A]
  [m : Module R A]
  [t : IsScalarTower R A A]
  [u : SMulCommClass R A A]
  h : ∀ y z w : A, associator y z w = associator z y w
  c : R
  y : A
  z : A
  w : A
/-- Left pre Lie scalar diagram. -/
noncomputable abbrev JQLeftPreLieScalarAssemblyInput : Type 1 :=
  JQLeftPreLieScalarAssemblyData
noncomputable abbrev JQLeftPreLieScalarAssemblyLaw0 (x : JQLeftPreLieScalarAssemblyInput) : Prop := letI := x.r; letI := x.a; letI := x.m; letI := x.t; letI := x.u; letI : LeftPreLieRing x.A := LeftPreLieRing.mk x.h; letI op1 : LeftPreLieAlgebra x.R x.A := LeftPreLieAlgebra.mk; ⁅@SMul.smul x.R x.A op1.toSMul x.c x.y,x.z⁆ = x.c • ⁅x.y,x.z⁆
noncomputable abbrev JQLeftPreLieScalarAssemblyLaw1 (x : JQLeftPreLieScalarAssemblyInput) : Prop := letI := x.r; letI := x.a; letI := x.m; letI := x.t; letI := x.u; letI : LeftPreLieRing x.A := LeftPreLieRing.mk x.h; letI : LeftPreLieAlgebra x.R x.A := LeftPreLieAlgebra.mk; ⁅x.y,⁅x.z,x.w⁆⁆ = ⁅⁅x.y,x.z⁆,x.w⁆ + ⁅x.z,⁅x.y,x.w⁆⁆
end
section
open CategoryTheory
structure JQRightPreLieScalarAssemblyData where
  R : Type
  A : Type
  [r : CommRing R]
  [a : NonUnitalNonAssocRing A]
  [m : Module R A]
  [t : IsScalarTower R A A]
  [u : SMulCommClass R A A]
  h : ∀ y z w : A, associator y z w = associator y w z
  c : R
  y : A
  z : A
  w : A
/-- Right pre Lie scalar diagram. -/
noncomputable abbrev JQRightPreLieScalarAssemblyInput : Type 1 :=
  JQRightPreLieScalarAssemblyData
noncomputable abbrev JQRightPreLieScalarAssemblyLaw0 (x : JQRightPreLieScalarAssemblyInput) : Prop := letI := x.r; letI := x.a; letI := x.m; letI := x.t; letI := x.u; letI : RightPreLieRing x.A := RightPreLieRing.mk x.h; letI op1 : RightPreLieAlgebra x.R x.A := RightPreLieAlgebra.mk; ⁅@SMul.smul x.R x.A op1.toSMul x.c x.y,x.z⁆ = x.c • ⁅x.y,x.z⁆
noncomputable abbrev JQRightPreLieScalarAssemblyLaw1 (x : JQRightPreLieScalarAssemblyInput) : Prop := letI := x.r; letI := x.a; letI := x.m; letI := x.t; letI := x.u; letI : RightPreLieRing x.A := RightPreLieRing.mk x.h; letI : RightPreLieAlgebra x.R x.A := RightPreLieAlgebra.mk; ⁅x.y,⁅x.z,x.w⁆⁆ = ⁅⁅x.y,x.z⁆,x.w⁆ + ⁅x.z,⁅x.y,x.w⁆⁆
end
section
open CategoryTheory
structure JQLieAdmissibleScalarAssemblyData where
  R : Type
  A : Type
  [r : CommRing R]
  [a : NonUnitalNonAssocRing A]
  [m : Module R A]
  [t : IsScalarTower R A A]
  [u : SMulCommClass R A A]
  h : ∀ y z w : A, associator y z w + associator w y z + associator z w y = associator z y w + associator w z y + associator y w z
  c : R
  y : A
  z : A
  w : A
/-- Lie admissible scalar diagram. -/
noncomputable abbrev JQLieAdmissibleScalarAssemblyInput : Type 1 :=
  JQLieAdmissibleScalarAssemblyData
noncomputable abbrev JQLieAdmissibleScalarAssemblyLaw0 (x : JQLieAdmissibleScalarAssemblyInput) : Prop := letI := x.r; letI := x.a; letI := x.m; letI := x.t; letI := x.u; letI : LieAdmissibleRing x.A := LieAdmissibleRing.mk x.h; letI op1 : LieAdmissibleAlgebra x.R x.A := LieAdmissibleAlgebra.mk; ⁅@SMul.smul x.R x.A op1.toSMul x.c x.y,x.z⁆ = x.c • ⁅x.y,x.z⁆
noncomputable abbrev JQLieAdmissibleScalarAssemblyLaw1 (x : JQLieAdmissibleScalarAssemblyInput) : Prop := letI := x.r; letI := x.a; letI := x.m; letI := x.t; letI := x.u; letI : LieAdmissibleRing x.A := LieAdmissibleRing.mk x.h; letI : LieAdmissibleAlgebra x.R x.A := LieAdmissibleAlgebra.mk; ⁅x.y,⁅x.z,x.w⁆⁆ = ⁅⁅x.y,x.z⁆,x.w⁆ + ⁅x.z,⁅x.y,x.w⁆⁆
end
section
open CategoryTheory
structure JQChainShapeAssemblyData where
  I : Type
  J : Type
  R : I → I → Prop
  h : ∀ {i j k}, R i j → R i k → j = k
  l : ∀ {i j k}, R i k → R j k → i = j
  T : ComplexShape J
  f : I → J
  k : Function.Injective f
  m : ∀ {i j}, R i j → T.Rel (f i) (f j)
  i : I
  j : I
  t : R i j
/-- Chain shape embedding diagram. -/
noncomputable abbrev JQChainShapeAssemblyInput : Type 1 :=
  JQChainShapeAssemblyData
noncomputable abbrev JQChainShapeAssemblyLaw0 (x : JQChainShapeAssemblyInput) : Prop := x.T.Rel ((ComplexShape.Embedding.mk (c := ComplexShape.mk x.R x.h x.l) (c' := x.T) x.f x.k x.m).f x.i) (x.f x.j)
end
section
open CategoryTheory
structure JQChainSignsAssemblyData where
  I : Type
  S : ComplexShape I
  f : I → ℤˣ
  h : ∀ {i j}, S.Rel i j → f j = -f i
  i : I
  j : I
  k : I
  t : S.Rel i j
  u : S.Rel j k
/-- Chain parity diagram. -/
noncomputable abbrev JQChainSignsAssemblyInput : Type 1 :=
  JQChainSignsAssemblyData
noncomputable abbrev JQChainSignsAssemblyLaw0 (x : JQChainSignsAssemblyInput) : Prop := (ComplexShape.EulerCharSigns.mk (c := x.S) x.f x.h).χ x.k = x.f x.i
end
section
open CategoryTheory
structure JQChainMapAssemblyData where
  I : Type
  C : Type
  [c : Category.{0} C]
  [z : Limits.HasZeroMorphisms C]
  S : ComplexShape I
  A : HomologicalComplex C S
  B : HomologicalComplex C S
  f : ∀ i, A.X i ⟶ B.X i
  h : ∀ i j, S.Rel i j → f i ≫ B.d i j = A.d i j ≫ f j
  i : I
  j : I
  t : S.Rel i j
/-- Chain differential comparison diagram. -/
noncomputable abbrev JQChainMapAssemblyInput : Type 1 :=
  JQChainMapAssemblyData
noncomputable abbrev JQChainMapAssemblyLaw0 (x : JQChainMapAssemblyInput) : Prop := letI := x.c; letI := x.z; (HomologicalComplex.Hom.mk (A := x.A) (B := x.B) x.f x.h).f x.i ≫ x.B.d x.i x.j = x.A.d x.i x.j ≫ x.f x.j
end
/-- two distinct points of a type in a specified order -/
abbrev JBDistinctPointCoordinates : Type _ := Σ A : Type, Σ a : A, {b : A // a ≠ b}
noncomputable abbrev JBDistinctPointCoordinatesProperty (x : JBDistinctPointCoordinates) : Prop := by
  rcases x with ⟨A,a,b,h⟩
  exact (TwoPointing.mk (a,b) h).toProd = (a,b)
/-- an integer kernel supported on ordered pairs with the first point below the second -/
abbrev JBIncidenceKernelEntry : Type _ := Σ A : Type, Σ _s : PartialOrder A, {f : A → A → ℤ // ∀ a b, ¬ a ≤ b → f a b = 0}
noncomputable abbrev JBIncidenceKernelEntryProperty (x : JBIncidenceKernelEntry) : Prop := by
  rcases x with ⟨A,h,f,i⟩
  exact letI := h; ∀ x y, (@IncidenceAlgebra.mk ℤ A _ _ f (fun {a b} => i a b)).toFun x y = f x y
/-- an indexed family of prototiles for a group action -/
abbrev JBTileIndexing : Type _ := Σ G : Type, Σ _g : Group G, Σ X : Type, Σ _a : MulAction G X, Σ I : Type, I → DiscreteTiling.Prototile G X
noncomputable abbrev JBTileIndexingProperty (x : JBTileIndexing) : Prop := by
  rcases x with ⟨G,h,X,a,I,f⟩
  exact letI := h; letI := a; ∀ i, (DiscreteTiling.Protoset.mk f).tiles i = f i
/-- a point equal to every element of its type -/
abbrev JBSingletonDesignation : Type _ := Σ A : Type, {a : A // ∀ x : A, x = a}
noncomputable abbrev JBSingletonDesignationProperty (x : JBSingletonDesignation) : Prop := by
  rcases x with ⟨A,a,h⟩
  exact (@Unique.mk A ⟨a⟩ h).default = a
/-- a system of distinct subsets indexed by a type -/
abbrev JBSubsetFamilyInclusion : Type _ := Σ A : Type, Σ I : Type, I ↪ Set A
noncomputable abbrev JBSubsetFamilyInclusionProperty (x : JBSubsetFamilyInclusion) : Prop := by
  rcases x with ⟨A,I,f⟩
  exact let q := @SetLike.mk I A f f.injective; ∀ i x, x ∈ q.coe i ↔ x ∈ f i
/-- a subset of a type used as a single filter generator -/
abbrev JBPrincipalBasePresentation : Type _ := Σ A : Type, Set A
noncomputable abbrev JBPrincipalBasePresentationProperty (x : JBPrincipalBasePresentation) : Prop := by
  rcases x with ⟨A,s⟩
  exact let q : CFilter (Set A) Unit := CFilter.mk (fun _ => s) () (fun _ _ => ()) (fun _ _ => le_rfl) (fun _ _ => le_rfl); let r : Filter.Realizer q.toFilter := Filter.Realizer.mk Unit q rfl; r.F.f r.F.pt = s
/-- the full power set as a topological basis with one of its members marked -/
abbrev JBFullTopologyBase : Type _ := Σ A : Type, Set A
noncomputable abbrev JBFullTopologyBaseProperty (x : JBFullTopologyBase) : Prop := by
  rcases x with ⟨A,s⟩
  exact let q : Ctop A (Set A) := Ctop.mk id (fun _ => Set.univ) (fun _ => Set.mem_univ _) (fun a b _ _ => a ∩ b) (fun _ _ _ h => h) (fun _ _ _ _ => Set.Subset.rfl); letI := q.toTopsp; let r := @Ctop.Realizer.mk A q.toTopsp (Set A) q rfl; r.F.f s = s
/-- a type of shapes with a family of positions for each of finitely many sorts -/
abbrev JBPositionProfile : Type _ := Σ n : ℕ, Σ A : Type, A → TypeVec.{0} n
noncomputable abbrev JBPositionProfileProperty (x : JBPositionProfile) : Prop := by
  rcases x with ⟨n,A,f⟩
  exact ∀ a, (@MvPFunctor.mk n A f).B a = f a
section
open CategoryTheory
structure JQShortChainAssemblyData where
  C : Type
  [c : Category.{0} C]
  [z : Limits.HasZeroMorphisms C]
  A : ShortComplex C
  B : ShortComplex C
  f : A.X₁ ⟶ B.X₁
  g : A.X₂ ⟶ B.X₂
  k : A.X₃ ⟶ B.X₃
  h : f ≫ B.f = A.f ≫ g
  t : g ≫ B.g = A.g ≫ k
/-- Short complex comparison diagram. -/
noncomputable abbrev JQShortChainAssemblyInput : Type 1 :=
  JQShortChainAssemblyData
noncomputable abbrev JQShortChainAssemblyLaw0 (x : JQShortChainAssemblyInput) : Prop := letI := x.c; letI := x.z; x.A.f ≫ (CategoryTheory.ShortComplex.Hom.mk (S₁ := x.A) (S₂ := x.B) x.f x.g x.k x.h x.t).τ₂ ≫ x.B.g = 0
end
section
open CategoryTheory
structure JQCoalgebraAssemblyData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  d : M →ₗ[R] TensorProduct R M M
  e : M →ₗ[R] R
  i : (TensorProduct.assoc R M M M).toLinearMap ∘ₗ d.rTensor M ∘ₗ d = d.lTensor M ∘ₗ d
  h : e.rTensor M ∘ₗ d = (TensorProduct.mk R R M) 1
  k : e.lTensor M ∘ₗ d = (TensorProduct.mk R M R).flip 1
  y : M
/-- Coassociative comultiplication diagram. -/
noncomputable abbrev JQCoalgebraAssemblyInput : Type 1 :=
  JQCoalgebraAssemblyData
noncomputable abbrev JQCoalgebraAssemblyLaw0 (x : JQCoalgebraAssemblyInput) : Prop := letI := x.r; letI := x.m; letI := x.u; letI : CoalgebraStruct x.R x.M := CoalgebraStruct.mk x.d x.e; letI obj : Coalgebra x.R x.M := Coalgebra.mk x.i x.h x.k; (x.e.rTensor x.M) (@CoalgebraStruct.comul x.R x.M _ _ _ obj.toCoalgebraStruct x.y) = TensorProduct.mk x.R x.R x.M 1 x.y
end
section
open CategoryTheory
structure JQCoalgebraDecompositionData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  [s : CoalgebraStruct R M]
  y : M
  I : Type
  S : Finset I
  f : I → M
  g : I → M
  h : ∑ i ∈ S, TensorProduct.mk R M M (f i) (g i) = CoalgebraStruct.comul (R := R) y
/-- Finite comultiplication expansion. -/
noncomputable abbrev JQCoalgebraDecompositionInput : Type 1 :=
  JQCoalgebraDecompositionData
noncomputable abbrev JQCoalgebraDecompositionLaw0 (x : JQCoalgebraDecompositionInput) : Prop := letI := x.r; letI := x.m; letI := x.u; letI := x.s; (∑ i ∈ (Coalgebra.Repr.mk (R := x.R) (a := x.y) x.S x.f x.g x.h).index, TensorProduct.mk x.R x.M x.M (x.f i) (x.g i)) = CoalgebraStruct.comul (R := x.R) x.y
end
section
open CategoryTheory
structure JQHopfAssemblyData where
  R : Type
  A : Type
  [r : CommRing R]
  [a : Ring A]
  [b : Bialgebra R A]
  s : A →ₗ[R] A
  h : LinearMap.mul' R A ∘ₗ s.rTensor A ∘ₗ CoalgebraStruct.comul = Algebra.linearMap R A ∘ₗ CoalgebraStruct.counit
  k : LinearMap.mul' R A ∘ₗ s.lTensor A ∘ₗ CoalgebraStruct.comul = Algebra.linearMap R A ∘ₗ CoalgebraStruct.counit
  y : A
/-- Antipode convolution diagram. -/
noncomputable abbrev JQHopfAssemblyInput : Type 1 :=
  JQHopfAssemblyData
noncomputable abbrev JQHopfAssemblyLaw0 (x : JQHopfAssemblyInput) : Prop := letI := x.r; letI := x.a; letI := x.b; letI : HopfAlgebraStruct x.R x.A := HopfAlgebraStruct.mk x.s; letI obj : HopfAlgebra x.R x.A := HopfAlgebra.mk x.h x.k; (LinearMap.mul' x.R x.A) ((obj.toHopfAlgebraStruct.antipode.rTensor x.A) (CoalgebraStruct.comul x.y)) = (LinearMap.mul' x.R x.A) ((x.s.lTensor x.A) (CoalgebraStruct.comul x.y))
end
section
open CategoryTheory
structure JQGrouplikeAssemblyData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  [s : Coalgebra R M]
  y : M
  h : IsGroupLikeElem R y
/-- Group like coalgebra element diagram. -/
noncomputable abbrev JQGrouplikeAssemblyInput : Type 1 :=
  JQGrouplikeAssemblyData
noncomputable abbrev JQGrouplikeAssemblyLaw0 (x : JQGrouplikeAssemblyInput) : Prop := letI := x.r; letI := x.m; letI := x.u; letI := x.s; CoalgebraStruct.counit (R := x.R) (GroupLike.mk x.y x.h).val = 1
noncomputable abbrev JQGrouplikeAssemblyLaw1 (x : JQGrouplikeAssemblyInput) : Prop := letI := x.r; letI := x.m; letI := x.u; letI := x.s; CoalgebraStruct.comul (R := x.R) (GroupLike.mk x.y x.h).val = TensorProduct.mk x.R x.M x.M x.y x.y
end
section
open CategoryTheory
structure JQLieExtensionAssemblyData where
  R : Type
  N : Type
  L : Type
  M : Type
  [r : CommRing R]
  [n : LieRing N]
  [l : LieRing L]
  [m : LieRing M]
  [u : LieAlgebra R N]
  [v : LieAlgebra R L]
  [w : LieAlgebra R M]
  i : N →ₗ⁅R⁆ L
  p : L →ₗ⁅R⁆ M
  h : LieAlgebra.IsExtension i p
  y : N
/-- Lie algebra exact sequence diagram. -/
noncomputable abbrev JQLieExtensionAssemblyInput : Type 1 :=
  JQLieExtensionAssemblyData
noncomputable abbrev JQLieExtensionAssemblyLaw0 (x : JQLieExtensionAssemblyInput) : Prop := letI := x.r; letI := x.n; letI := x.l; letI := x.m; letI := x.u; letI := x.v; letI := x.w; (LieAlgebra.Extension.mk x.L x.l x.v x.i x.p x.h).proj (x.i x.y) = 0
end
section
open CategoryTheory
structure JQLieRinehartMorphismData where
  R : Type
  A : Type
  L : Type
  [r : CommRing R]
  [a : CommRing A]
  [u : Algebra R A]
  [l : LieRing L]
  [m : Module A L]
  [b : LieRingModule L A]
  [w : LieAlgebra R L]
  σ : A →ₐ[R] A
  f : L →ₗ⁅R⁆ L
  h : ∀ (c : A) (y : L), f (c • y) = σ c • f y
  k : ∀ (c : A) (y : L), σ ⁅y,c⁆ = ⁅f y,σ c⁆
  c : A
  y : L
/-- Anchor compatible Lie map diagram. -/
noncomputable abbrev JQLieRinehartMorphismInput : Type 1 :=
  JQLieRinehartMorphismData
noncomputable abbrev JQLieRinehartMorphismLaw0 (x : JQLieRinehartMorphismInput) : Prop := letI := x.r; letI := x.a; letI := x.u; letI := x.l; letI := x.m; letI := x.b; letI := x.w; ⁅(LieRinehartAlgebra.Hom.mk (σ := x.σ) x.f x.h x.k).toLieHom x.y,x.σ x.c⁆ = x.σ ⁅x.y,x.c⁆
end
section
open CategoryTheory
structure JQSmithCoordinatesData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  N : Submodule R M
  I : Type
  n : ℕ
  e : Module.Basis I R M
  b : Module.Basis (Fin n) R N
  f : Fin n ↪ I
  a : Fin n → R
  h : ∀ i, (b i).val = a i • e (f i)
  i : Fin n
/-- Smith basis comparison diagram. -/
noncomputable abbrev JQSmithCoordinatesInput : Type 1 :=
  JQSmithCoordinatesData
noncomputable abbrev JQSmithCoordinatesLaw0 (x : JQSmithCoordinatesInput) : Prop := letI := x.r; letI := x.m; letI := x.u; (Module.Basis.SmithNormalForm.mk x.e x.b x.f x.a x.h).bM.repr (x.b x.i).val (x.f x.i) = x.a x.i
end
section
open CategoryTheory
structure JQSubmersiveAssemblyData where
  R : Type
  S : Type
  [r : CommRing R]
  [s : CommRing S]
  [a : Algebra R S]
  I : Type
  J : Type
  [j : Finite J]
  P : Algebra.Presentation R S I J
  f : J → I
  h : Function.Injective f
  k : IsUnit (Algebra.PreSubmersivePresentation.mk P f h).jacobian
  y : J
  z : J
/-- Submersive algebra presentation diagram. -/
noncomputable abbrev JQSubmersiveAssemblyInput : Type 1 :=
  JQSubmersiveAssemblyData
noncomputable abbrev JQSubmersiveAssemblyLaw0 (x : JQSubmersiveAssemblyInput) : Prop := letI := x.r; letI := x.s; letI := x.a; letI := x.j; (Algebra.SubmersivePresentation.mk (Algebra.PreSubmersivePresentation.mk x.P x.f x.h) x.k).map x.y = x.f x.z ↔ x.y = x.z
end
section
open CategoryTheory
structure JQAlgebraGeneratorAssemblyData where
  R : Type
  S : Type
  [r : CommRing R]
  [s : CommRing S]
  [u : Algebra R S]
  I : Type
  f : I → S
  t : S → MvPolynomial I R
  h : ∀ y, MvPolynomial.aeval f (t y) = y
  [a : Algebra (MvPolynomial I R) S]
  k : algebraMap (MvPolynomial I R) S = (MvPolynomial.aeval f).toRingHom
  y : S
/-- Polynomial generator lifting diagram. -/
noncomputable abbrev JQAlgebraGeneratorAssemblyInput : Type 1 :=
  JQAlgebraGeneratorAssemblyData
noncomputable abbrev JQAlgebraGeneratorAssemblyLaw0 (x : JQAlgebraGeneratorAssemblyInput) : Prop := letI := x.r; letI := x.s; letI := x.u; letI := x.a; MvPolynomial.aeval x.f ((Algebra.Generators.mk x.f x.t x.h x.a x.k).σ' x.y) = x.y
end
section
open CategoryTheory
structure JQExtensionComparisonData where
  R : Type
  S : Type
  [r : CommRing R]
  [s : CommRing S]
  [u : Algebra R S]
  P : Algebra.Extension R S
  Q : Algebra.Extension R S
  f : P.Ring →+* Q.Ring
  h : ∀ y : R, f (algebraMap R P.Ring y) = algebraMap R Q.Ring y
  k : ∀ y, algebraMap Q.Ring S (f y) = algebraMap P.Ring S y
  y : P.Ring
/-- Algebra extension comparison diagram. -/
noncomputable abbrev JQExtensionComparisonInput : Type 1 :=
  JQExtensionComparisonData
noncomputable abbrev JQExtensionComparisonLaw0 (x : JQExtensionComparisonInput) : Prop := letI := x.r; letI := x.s; letI := x.u; algebraMap x.Q.Ring x.S ((Algebra.Extension.Hom.mk (P := x.P) (P' := x.Q) x.f x.h x.k).toRingHom x.y) = algebraMap x.P.Ring x.S x.y
end
section
open CategoryTheory
structure JQBasicConstructibleAssemblyData where
  R : Type
  [r : CommRing R]
  n : ℕ
  f : R
  g : Fin n → R
  P : PrimeSpectrum R
/-- Constructible prime locus diagram. -/
noncomputable abbrev JQBasicConstructibleAssemblyInput : Type 1 :=
  JQBasicConstructibleAssemblyData
noncomputable abbrev JQBasicConstructibleAssemblyLaw0 (x : JQBasicConstructibleAssemblyInput) : Prop := letI := x.r; x.P ∈ (PrimeSpectrum.BasicConstructibleSetData.mk x.f x.n x.g).toSet ↔ (∀ i, x.g i ∈ x.P.asIdeal) ∧ x.f ∉ x.P.asIdeal
end
section
open CategoryTheory
structure JQWittCoefficientAssemblyData where
  A : Type
  p : ℕ
  f : ℕ → A
  g : ℕ → A
/-- Witt coefficient comparison diagram. -/
noncomputable abbrev JQWittCoefficientAssemblyInput : Type 1 :=
  JQWittCoefficientAssemblyData
noncomputable abbrev JQWittCoefficientAssemblyLaw0 (x : JQWittCoefficientAssemblyInput) : Prop := WittVector.mk' (p := x.p) x.f = WittVector.mk' (p := x.p) x.g ↔ ∀ i, x.f i = x.g i
end
section
open CategoryTheory
structure JQLocalSubringAssemblyData where
  R : Type
  [r : CommRing R]
  S : Subring R
  [s : IsLocalRing S]
  y : S
/-- Local subring diagram. -/
noncomputable abbrev JQLocalSubringAssemblyInput : Type 1 :=
  JQLocalSubringAssemblyData
noncomputable abbrev JQLocalSubringAssemblyLaw0 (x : JQLocalSubringAssemblyInput) : Prop := letI := x.r; letI := x.s; @IsUnit (LocalSubring.mk x.S).toSubring _ x.y ∨ IsUnit (1 - x.y)
end
section
open CategoryTheory
structure JQSylowAssemblyData where
  G : Type
  [g : Group G]
  [fin : Finite G]
  p : ℕ
  [prime : Fact (Nat.Prime p)]
  S : Subgroup G
  h : IsPGroup p S
  k : ∀ {Q : Subgroup G}, IsPGroup p Q → S ≤ Q → Q = S
  T : Subgroup G
  l : IsPGroup p T
/-- Maximal prime power subgroup diagram. -/
noncomputable abbrev JQSylowAssemblyInput : Type 1 :=
  JQSylowAssemblyData
noncomputable abbrev JQSylowAssemblyLaw0 (x : JQSylowAssemblyInput) : Prop := letI := x.g; letI := x.fin; letI := x.prime; (Sylow.mk x.S x.h x.k).toSubgroup ≤ x.T → x.T = x.S
end
section
open CategoryTheory
structure JQWittIsocrystalEquivalenceData where
  p : ℕ
  [hp : Fact (Nat.Prime p)]
  K : Type
  [k : Field K]
  [c : CharP K p]
  [r : PerfectRing K p]
  V : Type
  [v : AddCommGroup V]
  [u : WittVector.Isocrystal p K V]
  e : V ≃ₗ[FractionRing (WittVector p K)] V
  h : ∀ y, (WittVector.Isocrystal.frobenius (V := V) p K).toEquiv (e y) = e ((WittVector.Isocrystal.frobenius (V := V) p K).toEquiv y)
  y : V
/-- Isocrystal equivariance diagram. -/
noncomputable abbrev JQWittIsocrystalEquivalenceInput : Type 1 :=
  JQWittIsocrystalEquivalenceData
noncomputable abbrev JQWittIsocrystalEquivalenceLaw0 (x : JQWittIsocrystalEquivalenceInput) : Prop := letI := x.hp; letI := x.k; letI := x.c; letI := x.r; letI := x.v; letI := x.u; let f := WittVector.IsocrystalHom.mk (p := x.p) (k := x.K) x.e.toLinearMap x.h; let g := WittVector.IsocrystalEquiv.mk (p := x.p) (k := x.K) x.e x.h; (WittVector.Isocrystal.frobenius (V := x.V) x.p x.K).toEquiv (f.toLinearMap x.y) = g.toLinearEquiv ((WittVector.Isocrystal.frobenius (V := x.V) x.p x.K).toEquiv x.y)
end
section
open CategoryTheory
structure JQWittIsocrystalAssemblyData where
  p : ℕ
  [hp : Fact (Nat.Prime p)]
  K : Type
  [k : Field K]
  [c : CharP K p]
  [r : PerfectRing K p]
  V : Type
  [v : AddCommGroup V]
  [u : Module (FractionRing (WittVector p K)) V]
  f : V ≃ₛₗ[WittVector.FractionRing.frobeniusRingHom p K] V
  y : V
/-- Semilinear Frobenius diagram. -/
noncomputable abbrev JQWittIsocrystalAssemblyInput : Type 1 :=
  JQWittIsocrystalAssemblyData
noncomputable abbrev JQWittIsocrystalAssemblyLaw0 (x : JQWittIsocrystalAssemblyInput) : Prop := letI := x.hp; letI := x.k; letI := x.c; letI := x.r; letI := x.v; letI := x.u; (WittVector.Isocrystal.mk (p := x.p) (k := x.K) x.f).frob.toEquiv.symm (x.f.toEquiv x.y) = x.y
end
section
open CategoryTheory
structure JQQuadraticCategoryAssemblyData where
  R : Type
  [r : CommRing R]
  M : ModuleCat R
  N : ModuleCat R
  Q : QuadraticForm R M
  P : QuadraticForm R N
  f : QuadraticMap.Isometry Q P
  y : M
/-- Quadratic module comparison diagram. -/
noncomputable abbrev JQQuadraticCategoryAssemblyInput : Type 1 :=
  JQQuadraticCategoryAssemblyData
noncomputable abbrev JQQuadraticCategoryAssemblyLaw0 (x : JQQuadraticCategoryAssemblyInput) : Prop := letI := x.r; x.P ((QuadraticModuleCat.Hom.mk (V := QuadraticModuleCat.mk x.M x.Q) (W := QuadraticModuleCat.mk x.N x.P) x.f).toIsometry' x.y) = x.Q x.y
end
section
open CategoryTheory
structure JQShortSplittingAssemblyData where
  C : Type
  [c : Category.{0} C]
  [p : Preadditive C]
  S : ShortComplex C
  r : S.X₂ ⟶ S.X₁
  s : S.X₃ ⟶ S.X₂
  i : S.f ≫ r = 𝟙 _
  j : s ≫ S.g = 𝟙 _
  k : r ≫ S.f + S.g ≫ s = 𝟙 _
/-- Short complex splitting diagram. -/
noncomputable abbrev JQShortSplittingAssemblyInput : Type 1 :=
  JQShortSplittingAssemblyData
noncomputable abbrev JQShortSplittingAssemblyLaw0 (x : JQShortSplittingAssemblyInput) : Prop := letI := x.c; letI := x.p; (CategoryTheory.ShortComplex.Splitting.mk (S := x.S) x.r x.s x.i x.j x.k).r ≫ x.S.f ≫ x.r ≫ x.S.f = x.r ≫ x.S.f
end
section
open CategoryTheory
structure JQHomologyDataAssemblyData where
  C : Type
  [c : Category.{0} C]
  [z : Limits.HasZeroMorphisms C]
  S : ShortComplex C
  L : S.LeftHomologyData
  R : S.RightHomologyData
  e : L.H ≅ R.H
  h : L.π ≫ e.hom ≫ R.ι = L.i ≫ R.p
/-- Paired homology presentation diagram. -/
noncomputable abbrev JQHomologyDataAssemblyInput : Type 1 :=
  JQHomologyDataAssemblyData
noncomputable abbrev JQHomologyDataAssemblyLaw0 (x : JQHomologyDataAssemblyInput) : Prop := letI := x.c; letI := x.z; x.L.π ≫ (CategoryTheory.ShortComplex.HomologyData.mk (S := x.S) x.L x.R x.e x.h).iso.hom ≫ x.R.ι = x.L.i ≫ x.R.p
end
section
open CategoryTheory
structure JQTensorSignsAssemblyData where
  I : Type
  [a : AddMonoid I]
  S : ComplexShape I
  f : Multiplicative I →* ℤˣ
  l : ∀ p q r, S.Rel p q → S.Rel (p + r) (q + r)
  r : ∀ p q r, S.Rel p q → S.Rel (r + p) (r + q)
  h : ∀ p q, S.Rel p q → f (Multiplicative.ofAdd q) = -f (Multiplicative.ofAdd p)
  p : I
  q : I
  t : I
  k : S.Rel p q
/-- Tensor differential parity diagram. -/
noncomputable abbrev JQTensorSignsAssemblyInput : Type 1 :=
  JQTensorSignsAssemblyData
noncomputable abbrev JQTensorSignsAssemblyLaw0 (x : JQTensorSignsAssemblyInput) : Prop := letI := x.a; (ComplexShape.TensorSigns.mk (c := x.S) x.f x.l x.r x.h).ε' (Multiplicative.ofAdd (x.q + x.t)) = -x.f (Multiplicative.ofAdd (x.p + x.t))
end
section
open CategoryTheory
structure JQTopologicalModuleAssemblyData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  [t : TopologicalSpace R]
  [s : TopologicalSpace M]
  [a : IsTopologicalAddGroup M]
  [b : ContinuousSMul R M]
/-- Topological module forgetful diagram. -/
noncomputable abbrev JQTopologicalModuleAssemblyInput : Type 1 :=
  JQTopologicalModuleAssemblyData
noncomputable abbrev JQTopologicalModuleAssemblyLaw0 (x : JQTopologicalModuleAssemblyInput) : Prop := letI := x.r; letI := x.m; letI := x.u; letI := x.t; letI := x.s; letI := x.a; letI := x.b; (forget₂ (TopModuleCat x.R) (ModuleCat x.R)).obj (TopModuleCat.mk (ModuleCat.of x.R x.M)) = ModuleCat.of x.R x.M
end
section
open CategoryTheory
structure JQShortHomotopyEquivalenceData where
  C : Type
  [c : Category.{0} C]
  [p : Preadditive C]
  S : ShortComplex C
  T : ShortComplex C
  f : S ⟶ T
  g : T ⟶ S
  h : ShortComplex.Homotopy (f ≫ g) (𝟙 S)
  k : ShortComplex.Homotopy (g ≫ f) (𝟙 T)
  [s : S.HasHomology]
/-- Short complex homotopy comparison diagram. -/
noncomputable abbrev JQShortHomotopyEquivalenceInput : Type 1 :=
  JQShortHomotopyEquivalenceData
noncomputable abbrev JQShortHomotopyEquivalenceLaw0 (x : JQShortHomotopyEquivalenceInput) : Prop := letI := x.c; letI := x.p; letI := x.s; ShortComplex.homologyMap ((CategoryTheory.ShortComplex.HomotopyEquiv.mk x.f x.g x.h x.k).hom ≫ x.g) = 𝟙 x.S.homology
end
section
open CategoryTheory
structure JQQuotientRepresentativesData where
  R : Type
  [r : Ring R]
  S : R → R → Prop
  y : R
  z : R
/-- Ring quotient representative diagram. -/
noncomputable abbrev JQQuotientRepresentativesInput : Type 1 :=
  JQQuotientRepresentativesData
noncomputable abbrev JQQuotientRepresentativesLaw0 (x : JQQuotientRepresentativesInput) : Prop := letI := x.r; RingQuot.mk (r := x.S) (Quot.mk _ x.y) * RingQuot.mk (r := x.S) (Quot.mk _ x.z) = RingQuot.mk (r := x.S) (Quot.mk _ (x.y * x.z))
noncomputable abbrev JQQuotientRepresentativesLaw1 (x : JQQuotientRepresentativesInput) : Prop := letI := x.r; RingQuot.mk (r := x.S) (Quot.mk _ x.y) + RingQuot.mk (r := x.S) (Quot.mk _ x.z) = RingQuot.mk (r := x.S) (Quot.mk _ (x.y + x.z))
end
section
open CategoryTheory
structure JQIteratedActionConstructionData where
  A : Type
  f : A → A
  n : ℕ
  m : ℕ
  y : A
/-- Iterated action diagram. -/
noncomputable abbrev JQIteratedActionConstructionInput : Type 1 :=
  JQIteratedActionConstructionData
noncomputable abbrev JQIteratedActionConstructionLaw0 (x : JQIteratedActionConstructionInput) : Prop := IterateAddAct.mk (f := x.f) x.n +ᵥ x.y = IterateMulAct.mk (f := x.f) x.n • x.y
noncomputable abbrev JQIteratedActionConstructionLaw1 (x : JQIteratedActionConstructionInput) : Prop := IterateMulAct.mk (f := x.f) (x.n + x.m) • x.y = x.f^[x.n] (x.f^[x.m] x.y)
end
section
open CategoryTheory
structure JQWreathConstructionData where
  G : Type
  H : Type
  [g : Group G]
  [h : Group H]
  f : H → G
  k : H → G
  a : H
  b : H
  y : H
/-- Regular wreath product diagram. -/
noncomputable abbrev JQWreathConstructionInput : Type 1 :=
  JQWreathConstructionData
noncomputable abbrev JQWreathConstructionLaw0 (x : JQWreathConstructionInput) : Prop := letI := x.g; letI := x.h; (RegularWreathProduct.mk x.f x.a * RegularWreathProduct.mk x.k x.b).left x.y = x.f x.y * x.k (x.a⁻¹ * x.y)
noncomputable abbrev JQWreathConstructionLaw1 (x : JQWreathConstructionInput) : Prop := letI := x.g; letI := x.h; (RegularWreathProduct.mk x.f x.a * RegularWreathProduct.mk x.k x.b).right = x.a * x.b
end
section
open CategoryTheory
structure JQQuaternionConstructionData where
  R : Type
  [r : CommRing R]
  A : Type
  [a : Ring A]
  [u : Algebra R A]
  a₁ : R
  a₂ : R
  a₃ : R
  i : A
  j : A
  k : A
  h : i * i = a₁ • (1 : A) + a₂ • i
  l : j * j = a₃ • (1 : A)
  m : i * j = k
  n : j * i = a₂ • j - k
/-- Quaternion multiplication table diagram. -/
noncomputable abbrev JQQuaternionConstructionInput : Type 1 :=
  JQQuaternionConstructionData
noncomputable abbrev JQQuaternionConstructionLaw0 (x : JQQuaternionConstructionInput) : Prop := letI := x.r; letI := x.a; letI := x.u; (QuaternionAlgebra.Basis.mk (c₁ := x.a₁) (c₂ := x.a₂) (c₃ := x.a₃) x.i x.j x.k x.h x.l x.m x.n).i * x.j + x.j * x.i = x.a₂ • x.j
end
section
open CategoryTheory
structure JQEtaleConstructionData where
  R : Type
  S : Type
  [r : CommRing R]
  [s : CommRing S]
  [a : Algebra R S]
  f : Polynomial R
  g : Polynomial R
  h : f.Monic
  k : ∃ p q : Polynomial R, ∃ n : ℕ, Polynomial.derivative f * p + f * q = g ^ n
  y : S
  t : (StandardEtalePair.mk f h g k).HasMap y
  u : Function.Bijective ((StandardEtalePair.mk f h g k).lift y t)
/-- Standard etale lifting diagram. -/
noncomputable abbrev JQEtaleConstructionInput : Type 1 :=
  JQEtaleConstructionData
noncomputable abbrev JQEtaleConstructionLaw0 (x : JQEtaleConstructionInput) : Prop := letI := x.r; letI := x.s; letI := x.a; Polynomial.aeval (StandardEtalePresentation.mk (StandardEtalePair.mk x.f x.h x.g x.k) x.y x.t x.u).x x.f = 0
noncomputable abbrev JQEtaleConstructionLaw1 (x : JQEtaleConstructionInput) : Prop := letI := x.r; letI := x.s; letI := x.a; IsUnit (Polynomial.aeval (StandardEtalePresentation.mk (StandardEtalePair.mk x.f x.h x.g x.k) x.y x.t x.u).x x.g)
end
section
open CategoryTheory
structure JQDifferentialConstructionData where
  R : Type
  [r : CommRing R]
  d : Derivation ℤ R R
  y : R
/-- Differential ring square diagram. -/
noncomputable abbrev JQDifferentialConstructionInput : Type 1 :=
  JQDifferentialConstructionData
noncomputable abbrev JQDifferentialConstructionLaw0 (x : JQDifferentialConstructionInput) : Prop := letI := x.r; let w := Differential.mk x.d; w.deriv (x.y * x.y) = x.y * x.d x.y + x.y * x.d x.y
end
section
open CategoryTheory
structure JQSubDividedPowerConstructionData where
  A : Type
  [a : CommRing A]
  I : Ideal A
  p : DividedPowers I
  J : Ideal A
  h : J ≤ I
  k : ∀ n : ℕ, n ≠ 0 → ∀ y ∈ J, p.dpow n y ∈ J
  y : J
  n : ℕ
/-- Divided power subideal diagram. -/
noncomputable abbrev JQSubDividedPowerConstructionInput : Type 1 :=
  JQSubDividedPowerConstructionData
noncomputable abbrev JQSubDividedPowerConstructionLaw0 (x : JQSubDividedPowerConstructionInput) : Prop := letI := x.a; x.p.dpow (x.n + 1) x.y.val ∈ (DividedPowers.SubDPIdeal.mk (hI := x.p) x.J x.h x.k).carrier
end
section
open CategoryTheory
structure JQDividedPowerMorphismData where
  A : Type
  B : Type
  [a : CommRing A]
  [b : CommRing B]
  I : Ideal A
  J : Ideal B
  p : DividedPowers I
  q : DividedPowers J
  f : A →+* B
  h : Ideal.map f I ≤ J
  k : ∀ {n : ℕ}, ∀ y ∈ I, q.dpow n (f y) = f (p.dpow n y)
  y : I
  n : ℕ
/-- Divided power comparison diagram. -/
noncomputable abbrev JQDividedPowerMorphismInput : Type 1 :=
  JQDividedPowerMorphismData
noncomputable abbrev JQDividedPowerMorphismLaw0 (x : JQDividedPowerMorphismInput) : Prop := letI := x.a; letI := x.b; (DividedPowers.DPMorphism.mk (hI := x.p) (hJ := x.q) x.f x.h x.k).toRingHom (x.p.dpow x.n x.y.val) = x.q.dpow x.n (x.f x.y.val)
end
section
open CategoryTheory
structure JQDiscreteUniformizerData where
  R : Type
  Γ : Type
  [r : Ring R]
  [g : LinearOrderedCommGroupWithZero Γ]
  v : Valuation R Γ
  [d : v.IsRankOneDiscrete]
  y : v.integer
  h : v.IsUniformizer y.val
/-- Discrete valuation uniformizer diagram. -/
noncomputable abbrev JQDiscreteUniformizerInput : Type 1 :=
  JQDiscreteUniformizerData
noncomputable abbrev JQDiscreteUniformizerLaw0 (x : JQDiscreteUniformizerInput) : Prop := letI := x.r; letI := x.g; letI := x.d; x.v (Valuation.Uniformizer.mk (v := x.v) x.y x.h).val.val < 1
end
section
open CategoryTheory
structure JQValuationRankAssemblyData where
  R : Type
  Γ : Type
  [r : Ring R]
  [g : LinearOrderedCommGroupWithZero Γ]
  v : Valuation R Γ
  [n : v.IsNontrivial]
  f : (MonoidWithZeroHom.ofClass v).ValueGroup₀ →*₀ NNReal
  h : StrictMono f
  y : (MonoidWithZeroHom.ofClass v).ValueGroup₀
  z : (MonoidWithZeroHom.ofClass v).ValueGroup₀
  k : y < z
/-- Rank one valuation embedding diagram. -/
noncomputable abbrev JQValuationRankAssemblyInput : Type 1 :=
  JQValuationRankAssemblyData
noncomputable abbrev JQValuationRankAssemblyLaw0 (x : JQValuationRankAssemblyInput) : Prop := letI := x.r; letI := x.g; letI := x.n; letI : x.v.RankLeOne := Valuation.RankLeOne.mk (v := x.v) x.f x.h; (Valuation.RankOne.mk (v := x.v)).toRankLeOne.hom' x.y < x.f x.z
end
section
open CategoryTheory
structure JQValuativeRelationAssemblyData where
  R : Type
  [r : Ring R]
  [s : ValuativeRel R]
  f : ValuativeRel.ValueGroupWithZero R →*₀ NNReal
  h : StrictMono f
  y : ValuativeRel.ValueGroupWithZero R
  z : ValuativeRel.ValueGroupWithZero R
/-- Valuative relation embedding diagram. -/
noncomputable abbrev JQValuativeRelationAssemblyInput : Type 1 :=
  JQValuativeRelationAssemblyData
noncomputable abbrev JQValuativeRelationAssemblyLaw0 (x : JQValuativeRelationAssemblyInput) : Prop := letI := x.r; letI := x.s; (ValuativeRel.RankLeOneStruct.mk (R := x.R) x.f x.h).emb x.y ≤ x.f x.z ↔ x.y ≤ x.z
end
section
open CategoryTheory
structure JQGrassmannianAssemblyData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [u : Module R M]
  N : Submodule R M
  k : ℕ
  f : Module.Finite R (M ⧸ N)
  p : Module.Projective R (M ⧸ N)
  h : ∀ t : PrimeSpectrum R, Module.rankAtStalk (M ⧸ N) t = k
  t : PrimeSpectrum R
/-- Constant quotient rank diagram. -/
noncomputable abbrev JQGrassmannianAssemblyInput : Type 1 :=
  JQGrassmannianAssemblyData
noncomputable abbrev JQGrassmannianAssemblyLaw0 (x : JQGrassmannianAssemblyInput) : Prop := letI := x.r; letI := x.m; letI := x.u; Module.rankAtStalk (x.M ⧸ (Module.Grassmannian.mk (k := x.k) x.N x.f x.p x.h).toSubmodule) x.t = x.k
end
section
open CategoryTheory
structure JQRootableByAssemblyData where
  A : Type
  T : Type
  [m : Monoid A]
  [p : Pow A T]
  [z : Zero T]
  f : A → T → A
  h : ∀ a, f a 0 = 1
  q : ∀ {t : T} (a : A), t ≠ 0 → f a t ^ t = a
  y : A
  t : T
  ht : t ≠ 0
/-- Power root selection diagram. -/
noncomputable abbrev JQRootableByAssemblyInput : Type 1 :=
  JQRootableByAssemblyData
noncomputable abbrev JQRootableByAssemblyLaw0 (x : JQRootableByAssemblyInput) : Prop := letI := x.m; letI := x.p; letI := x.z; (RootableBy.mk x.f x.h x.q).root x.y x.t ^ x.t = x.y
end
section
open CategoryTheory
structure JQDivisibleByAssemblyData where
  A : Type
  T : Type
  [m : AddMonoid A]
  [p : SMul T A]
  [z : Zero T]
  f : A → T → A
  h : ∀ a, f a 0 = 0
  q : ∀ {t : T} (a : A), t ≠ 0 → t • f a t = a
  y : A
  t : T
  ht : t ≠ 0
/-- Scalar division selection diagram. -/
noncomputable abbrev JQDivisibleByAssemblyInput : Type 1 :=
  JQDivisibleByAssemblyData
noncomputable abbrev JQDivisibleByAssemblyLaw0 (x : JQDivisibleByAssemblyInput) : Prop := letI := x.m; letI := x.p; letI := x.z; x.t • (DivisibleBy.mk x.f x.h x.q).div x.y x.t = x.y
end
section
open CategoryTheory
structure JQHahnAssemblyData where
  G : Type
  R : Type
  [p : PartialOrder G]
  [m : AddCommMonoid R]
  I : Type
  f : I → HahnSeries G R
  h : (⋃ i, (f i).support).IsPWO
  q : ∀ g, {i | (f i).coeff g ≠ 0}.Finite
  t : G
/-- Summable Hahn family diagram. -/
noncomputable abbrev JQHahnAssemblyInput : Type 1 :=
  JQHahnAssemblyData
noncomputable abbrev JQHahnAssemblyLaw0 (x : JQHahnAssemblyInput) : Prop := letI := x.p; letI := x.m; {i | ((HahnSeries.SummableFamily.mk x.f x.h x.q) i).coeff x.t ≠ 0}.Finite
end
section
open CategoryTheory
structure JQPermCycleAssemblyData where
  A : Type
  [d : DecidableEq A]
  [u : Fintype A]
  g : Equiv.Perm A
  f : g.cycleFactorsFinset → A
  h : ∀ c, f c ∈ c.val.support
  t : g.cycleFactorsFinset
/-- Cycle representative diagram. -/
noncomputable abbrev JQPermCycleAssemblyInput : Type 1 :=
  JQPermCycleAssemblyData
noncomputable abbrev JQPermCycleAssemblyLaw0 (x : JQPermCycleAssemblyInput) : Prop := letI := x.d; letI := x.u; (Equiv.Perm.Basis.mk (g := x.g) x.f x.h) x.t ∈ x.t.val.support
end
section
open CategoryTheory
structure JQIdealFilteredAssemblyData where
  R : Type
  [r : CommRing R]
  I : Ideal R
  M : Type
  [a : AddCommGroup M]
  [m : Module R M]
  N : ℕ → Submodule R M
  h : ∀ i, N (i+1) ≤ N i
  q : ∀ i, I • N i ≤ N (i+1)
  n : ℕ
/-- Ideal filtration diagram. -/
noncomputable abbrev JQIdealFilteredAssemblyInput : Type 1 :=
  JQIdealFilteredAssemblyData
noncomputable abbrev JQIdealFilteredAssemblyLaw0 (x : JQIdealFilteredAssemblyInput) : Prop := letI := x.r; letI := x.a; letI := x.m; (Ideal.Filtration.mk (I := x.I) x.N x.h x.q).N (x.n + 1) ≤ x.N x.n
noncomputable abbrev JQIdealFilteredAssemblyLaw1 (x : JQIdealFilteredAssemblyInput) : Prop := letI := x.r; letI := x.a; letI := x.m; x.I • x.N x.n ≤ (Ideal.Filtration.mk (I := x.I) x.N x.h x.q).N (x.n + 1)
end
section
open CategoryTheory
structure JQCliffordEvenAssemblyData where
  R : Type
  [r : CommRing R]
  M : Type
  [a : AddCommGroup M]
  [m : Module R M]
  Q : QuadraticForm R M
  A : Type
  [s : Ring A]
  [b : Algebra R A]
  f : M →ₗ[R] M →ₗ[R] A
  h : ∀ v, f v v = algebraMap R A (Q v)
  q : ∀ u v w, f u v * f v w = Q v • f u w
  u : M
  v : M
  w : M
/-- Even Clifford contraction diagram. -/
noncomputable abbrev JQCliffordEvenAssemblyInput : Type 1 :=
  JQCliffordEvenAssemblyData
noncomputable abbrev JQCliffordEvenAssemblyLaw0 (x : JQCliffordEvenAssemblyInput) : Prop := letI := x.r; letI := x.a; letI := x.m; letI := x.s; letI := x.b; (CliffordAlgebra.EvenHom.mk (Q := x.Q) x.f x.h x.q).bilin x.u x.v * x.f x.v x.w = x.Q x.v • x.f x.u x.w
end
section
open CategoryTheory
structure JQHomogeneousFractionAssemblyData where
  R : Type
  [r : CommRing R]
  G : ℕ → Submodule R R
  S : Submonoid R
  d : ℕ
  u : G d
  v : G d
  h : v.val ∈ S
/-- Graded denominator diagram. -/
noncomputable abbrev JQHomogeneousFractionAssemblyInput : Type 1 :=
  JQHomogeneousFractionAssemblyData
noncomputable abbrev JQHomogeneousFractionAssemblyLaw0 (x : JQHomogeneousFractionAssemblyInput) : Prop := letI := x.r; (HomogeneousLocalization.NumDenSameDeg.mk (𝒜 := x.G) (x := x.S) x.d x.u x.v x.h).den.val ∈ x.S
end
section
open CategoryTheory
open scoped ModuleCat.Algebra in
structure JQMoritaAssemblyData where
  R : Type
  [r : CommSemiring R]
  A : Type
  [a : Ring A]
  [c : Algebra R A]
  B : Type
  [b : Ring B]
  [d : Algebra R B]
  e : ModuleCat.{0} A ≌ ModuleCat.{0} B
  h : CategoryTheory.Functor.Linear R e.functor
  X : ModuleCat.{0} A
/-- Linear module equivalence diagram. -/
noncomputable abbrev JQMoritaAssemblyInput : Type 1 :=
  JQMoritaAssemblyData
noncomputable abbrev JQMoritaAssemblyLaw0 (x : JQMoritaAssemblyInput) : Prop := letI := x.r; letI := x.a; letI := x.c; letI := x.b; letI := x.d; (MoritaEquivalence.mk (R := x.R) x.e x.h).eqv.functor.map (𝟙 x.X) = 𝟙 (x.e.functor.obj x.X)
end
section
open CategoryTheory
structure JQHomologyMapAssemblyData where
  C : Type
  [c : Category.{0} C]
  [z : Limits.HasZeroMorphisms C]
  S : ShortComplex C
  T : ShortComplex C
  f : S ⟶ T
  a : S.HomologyData
  b : T.HomologyData
  i : a.left.K ⟶ b.left.K
  l : a.left.H ⟶ b.left.H
  ci : i ≫ b.left.i = a.left.i ≫ f.τ₂
  cf : a.left.f' ≫ i = f.τ₁ ≫ b.left.f'
  cp : a.left.π ≫ l = i ≫ b.left.π
  q : a.right.Q ⟶ b.right.Q
  r : a.right.H ⟶ b.right.H
  cq : a.right.p ≫ q = f.τ₂ ≫ b.right.p
  cg : q ≫ b.right.g' = a.right.g' ≫ f.τ₃
  cr : r ≫ b.right.ι = a.right.ι ≫ q
/-- Paired homology morphism diagram. -/
noncomputable abbrev JQHomologyMapAssemblyInput : Type 1 :=
  JQHomologyMapAssemblyData
noncomputable abbrev JQHomologyMapAssemblyLaw0 (x : JQHomologyMapAssemblyInput) : Prop := letI := x.c; letI := x.z; let m := (CategoryTheory.ShortComplex.HomologyMapData.mk (φ := x.f) (h₁ := x.a) (h₂ := x.b) (CategoryTheory.ShortComplex.LeftHomologyMapData.mk x.i x.l x.ci x.cf x.cp) (CategoryTheory.ShortComplex.RightHomologyMapData.mk x.q x.r x.cq x.cg x.cr)); m.left.φH ≫ x.b.iso.hom = x.a.iso.hom ≫ m.right.φH
end
section
open CategoryTheory
structure JQLeftResolutionAssemblyData where
  C : Type
  A : Type
  [c : Category.{0} C]
  [a : Category.{0} A]
  i : C ⥤ A
  F : A ⥤ C
  p : F ⋙ i ⟶ 𝟭 A
  h : ∀ X, Epi (p.app X)
  X : A
/-- Functorial covering diagram. -/
noncomputable abbrev JQLeftResolutionAssemblyInput : Type 1 :=
  JQLeftResolutionAssemblyData
noncomputable abbrev JQLeftResolutionAssemblyLaw0 (x : JQLeftResolutionAssemblyInput) : Prop := letI := x.c; letI := x.a; Epi ((CategoryTheory.Abelian.LeftResolution.mk (ι := x.i) x.F x.p x.h).π.app x.X)
end
section
open CategoryTheory
structure JQChainHomotopyAssemblyData where
  C : Type
  [c : Category.{0} C]
  [a : Preadditive C]
  I : Type
  w : ComplexShape I
  S : HomologicalComplex C w
  T : HomologicalComplex C w
  f : S ⟶ T
  g : T ⟶ S
  h : ∀ i j, S.X i ⟶ S.X j
  z : ∀ i j, ¬w.Rel j i → h i j = 0
  b : ∀ i, (f ≫ g).f i = dNext (C := S) (D := S) i h + prevD (C := S) (D := S) i h + 𝟙 (S.X i)
  k : Homotopy (g ≫ f) (𝟙 T)
  i : I
  j : I
  t : ¬w.Rel j i
/-- Chain equivalence diagram. -/
noncomputable abbrev JQChainHomotopyAssemblyInput : Type 1 :=
  JQChainHomotopyAssemblyData
noncomputable abbrev JQChainHomotopyAssemblyLaw0 (x : JQChainHomotopyAssemblyInput) : Prop := letI := x.c; letI := x.a; (HomotopyEquiv.mk x.f x.g (Homotopy.mk x.h x.z x.b) x.k).homotopyHomInvId.hom x.i x.j = 0
end
section
open CategoryTheory
structure JQSheafLinearAssemblyData where
  C : Type
  [c : Category.{0} C]
  J : GrothendieckTopology C
  R : Sheaf J RingCat.{0}
  M : ∀ X, ModuleCat.{0} (R.obj.obj X)
  p : ∀ {U V} (g : U ⟶ V), M U ⟶ (ModuleCat.restrictScalars (R.obj.map g).hom).obj (M V)
  i : ∀ X, p (𝟙 X) = (ModuleCat.restrictScalarsId' (R.obj.map (𝟙 X)).hom (congrArg RingCat.Hom.hom (R.obj.map_id X))).inv.app _
  k : ∀ {U V W} (f : U ⟶ V) (g : V ⟶ W), p (f ≫ g) = p f ≫ (ModuleCat.restrictScalars _).map (p g) ≫ (ModuleCat.restrictScalarsComp' (R.obj.map f).hom (R.obj.map g).hom (R.obj.map (f ≫ g)).hom (congrArg RingCat.Hom.hom <| R.obj.map_comp f g)).inv.app _
  h : Presheaf.IsSheaf J (PresheafOfModules.mk (R := R.obj) M p i k).presheaf
  X : Cᵒᵖ
  Y : Cᵒᵖ
  f : X ⟶ Y
  r : R.obj.obj X
  v : M X
/-- Module sheaf restriction diagram. -/
noncomputable abbrev JQSheafLinearAssemblyInput : Type 1 :=
  JQSheafLinearAssemblyData
noncomputable abbrev JQSheafLinearAssemblyLaw0 (x : JQSheafLinearAssemblyInput) : Prop := letI := x.c; let S := SheafOfModules.mk (R := x.R) (PresheafOfModules.mk (R := x.R.obj) x.M x.p x.i x.k) x.h; S.val.map x.f (x.r • x.v) = x.R.obj.map x.f x.r • S.val.map x.f x.v
end
section
open CategoryTheory
structure JQSheafMapAssemblyData where
  C : Type
  [c : Category.{0} C]
  J : GrothendieckTopology C
  R : Sheaf J RingCat.{0}
  M : SheafOfModules.{0} R
  X : Cᵒᵖ
  Y : Cᵒᵖ
  f : X ⟶ Y
  N : SheafOfModules.{0} R
  a : ∀ X, M.val.obj X ⟶ N.val.obj X
  h : ∀ {U V} (g : U ⟶ V), M.val.map g ≫ (ModuleCat.restrictScalars (R.obj.map g).hom).map (a V) = a U ≫ N.val.map g
/-- Module sheaf transformation diagram. -/
noncomputable abbrev JQSheafMapAssemblyInput : Type 1 :=
  JQSheafMapAssemblyData
noncomputable abbrev JQSheafMapAssemblyLaw0 (x : JQSheafMapAssemblyInput) : Prop := letI := x.c; let u := SheafOfModules.Hom.mk (X := x.M) (Y := x.N) (PresheafOfModules.Hom.mk x.a x.h); x.M.val.map x.f ≫ (ModuleCat.restrictScalars (x.R.obj.map x.f).hom).map (u.val.app x.Y) = u.val.app x.X ≫ x.N.val.map x.f
end
section
open CategoryTheory
structure JQSheafSubmoduleAssemblyData where
  C : Type
  [c : Category.{0} C]
  J : GrothendieckTopology C
  R : Sheaf J RingCat.{0}
  M : SheafOfModules.{0} R
  X : Cᵒᵖ
  Y : Cᵒᵖ
  f : X ⟶ Y
  N : ∀ X, Submodule (R.obj.obj X) (M.val.obj X)
  k : ∀ {U V} (g : U ⟶ V), N U ≤ Submodule.comap (M.val.restrictₛₗ g) (N V)
  h : ∀ ⦃U⦄ (s : M.val.obj U), (PresheafOfModules.Submodule.mk (M := M.val) N k).toSubfunctor.sieveOfSection s ∈ J U.unop → s ∈ N U
  v : M.val.obj X
  t : v ∈ N X
/-- Subsheaf restriction diagram. -/
noncomputable abbrev JQSheafSubmoduleAssemblyInput : Type 1 :=
  JQSheafSubmoduleAssemblyData
noncomputable abbrev JQSheafSubmoduleAssemblyLaw0 (x : JQSheafSubmoduleAssemblyInput) : Prop := letI := x.c; let L := SheafOfModules.Submodule.mk (M := x.M) (PresheafOfModules.Submodule.mk x.N x.k) x.h; x.M.val.restrictₛₗ x.f x.v ∈ L.toSubmodule.obj x.Y
end
section
open CategoryTheory
structure JQRootMapAssemblyData where
  I : Type
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [a : Module R M]
  N : Type
  [n : AddCommGroup N]
  [b : Module R N]
  P : RootPairing I R M N
  f : M →ₗ[R] M
  g : N →ₗ[R] N
  e : I ≃ I
  t : f.dualMap ∘ₗ P.flip.toPerfPair = P.flip.toPerfPair ∘ₗ g
  h : f ∘ P.root = P.root ∘ e
  k : g ∘ P.coroot = P.coroot ∘ e.symm
  u : Function.Bijective f
  v : Function.Bijective g
  i : I
/-- Root pairing automorphism diagram. -/
noncomputable abbrev JQRootMapAssemblyInput : Type 1 :=
  JQRootMapAssemblyData
noncomputable abbrev JQRootMapAssemblyLaw0 (x : JQRootMapAssemblyInput) : Prop := letI := x.r; letI := x.m; letI := x.a; letI := x.n; letI := x.b; (RootPairing.Equiv.mk (P := x.P) (Q := x.P) (RootPairing.Hom.mk x.f x.g x.e x.t x.h x.k) x.u x.v).toHom.weightMap (x.P.root x.i) = x.P.root (x.e x.i)
end
section
open CategoryTheory
open scoped Pointwise
structure JQIwasawaAssemblyData where
  G : Type
  [g : Group G]
  X : Type
  [m : MulAction G X]
  T : X → Subgroup G
  c : ∀ x, IsMulCommutative (T x)
  k : ∀ g : G, ∀ x, T (g • x) = MulAut.conj g • T x
  h : iSup T = ⊤
  y : X
  u : G
/-- Iwasawa subgroup diagram. -/
noncomputable abbrev JQIwasawaAssemblyInput : Type 1 :=
  JQIwasawaAssemblyData
noncomputable abbrev JQIwasawaAssemblyLaw0 (x : JQIwasawaAssemblyInput) : Prop := letI := x.g; letI := x.m; (MulAction.IwasawaStructure.mk x.T x.c x.k x.h).T (x.u • x.y) = MulAut.conj x.u • x.T x.y
end
section
open CategoryTheory
structure JQBaerAssemblyData where
  R : Type
  [r : Ring R]
  Q : Type
  [q : AddCommGroup Q]
  [a : Module R Q]
  M : Type
  [m : AddCommGroup M]
  [b : Module R M]
  N : Type
  [n : AddCommGroup N]
  [c : Module R N]
  i : M →ₗ[R] N
  f : M →ₗ[R] Q
  p : N →ₗ.[R] Q
  h : i.range ≤ p.domain
  k : ∀ y, f y = p ⟨i y, h ⟨y, rfl⟩⟩
  y : M
/-- Partial linear extension diagram. -/
noncomputable abbrev JQBaerAssemblyInput : Type 1 :=
  JQBaerAssemblyData
noncomputable abbrev JQBaerAssemblyLaw0 (x : JQBaerAssemblyInput) : Prop := letI := x.r; letI := x.q; letI := x.a; letI := x.m; letI := x.b; letI := x.n; letI := x.c; (Module.Baer.ExtensionOf.mk (i := x.i) (f := x.f) x.p x.h x.k).toLinearPMap ⟨x.i x.y, x.h ⟨x.y, rfl⟩⟩ = x.f x.y
end
section
open CategoryTheory
structure JQBinomialAssemblyData where
  R : Type
  [a : AddCommMonoid R]
  [p : Pow R ℕ]
  [t : IsAddTorsionFree R]
  f : R → ℕ → R
  h : ∀ r n, Nat.factorial n • f r n = (ascPochhammer ℕ n).smeval r
  r : R
  n : ℕ
/-- Multichoose operation diagram. -/
noncomputable abbrev JQBinomialAssemblyInput : Type 1 :=
  JQBinomialAssemblyData
noncomputable abbrev JQBinomialAssemblyLaw0 (x : JQBinomialAssemblyInput) : Prop := letI := x.a; letI := x.p; letI := x.t; x.n.factorial • (BinomialRing.mk x.f x.h).multichoose x.r x.n = (ascPochhammer ℕ x.n).smeval x.r
end
section
open CategoryTheory
structure JQEquidecompositionAssemblyData where
  X : Type
  G : Type
  [s : SMul G X]
  e : PartialEquiv X X
  h : ∃ S : Finset G, Equidecomp.IsDecompOn e e.source S
  y : X
  t : y ∈ e.source
/-- Piecewise action equivalence diagram. -/
noncomputable abbrev JQEquidecompositionAssemblyInput : Type 1 :=
  JQEquidecompositionAssemblyData
noncomputable abbrev JQEquidecompositionAssemblyLaw0 (x : JQEquidecompositionAssemblyInput) : Prop := letI := x.s; (Equidecomp.mk (G := x.G) x.e x.h).toPartialEquiv.symm (x.e x.y) = x.y
end
section
open CategoryTheory
structure JQDpowAssemblyData where
  R : Type
  [r : CommRing R]
  I : Ideal R
  f : ℕ → R → R
  d : ∀ {n a}, a ∉ I → f n a = 0
  e : ∀ {a}, a ∈ I → f 0 a = 1
  o : ∀ {a}, a ∈ I → f 1 a = a
  t : ∀ {n a}, n ≠ 0 → a ∈ I → f n a ∈ I
  p : ∀ {n a b}, a ∈ I → b ∈ I → f n (a + b) = ∑ k ∈ Finset.HasAntidiagonal.antidiagonal n, f k.1 a * f k.2 b
  s : ∀ {n a b}, b ∈ I → f n (a * b) = a ^ n * f n b
  m : ∀ {i j : ℕ} {a}, a ∈ I → f i a * f j a = ↑((i + j).choose i) * f (i + j) a
  c : ∀ {i j : ℕ} {a}, j ≠ 0 → a ∈ I → f i (f j a) = ↑(i.uniformBell j) * f (i * j) a
  y : R
  h : y ∈ I
  n : ℕ
/-- Ideal divided power operation diagram. -/
noncomputable abbrev JQDpowAssemblyInput : Type 1 :=
  JQDpowAssemblyData
noncomputable abbrev JQDpowAssemblyLaw0 (x : JQDpowAssemblyInput) : Prop := letI := x.r; (x.n.factorial : x.R) * (DividedPowers.mk (I := x.I) x.f x.d x.e x.o x.t x.p x.s x.m x.c).dpow x.n x.y = x.y ^ x.n
end
section
open CategoryTheory
structure JQOreAssemblyData where
  R : Type
  [m : Monoid R]
  S : Submonoid R
  h : ∀ a b : R, ∀ s : S, a * ↑s = b * ↑s → ∃ t : S, ↑t * a = ↑t * b
  f : R → S → R
  d : R → S → S
  e : ∀ a s, ↑(d a s) * a = f a s * ↑s
  y : R
  t : S
/-- Ore denominator diagram. -/
noncomputable abbrev JQOreAssemblyInput : Type 1 :=
  JQOreAssemblyData
noncomputable abbrev JQOreAssemblyLaw0 (x : JQOreAssemblyInput) : Prop := letI := x.m; ↑((OreLocalization.OreSet.mk (S := x.S) x.h x.f x.d x.e).oreDenom x.y x.t) * x.y = (OreLocalization.OreSet.mk (S := x.S) x.h x.f x.d x.e).oreNum x.y x.t * ↑x.t
end
section
open CategoryTheory
structure JQAdditiveOreAssemblyData where
  R : Type
  [m : AddMonoid R]
  S : AddSubmonoid R
  h : ∀ a b : R, ∀ s : S, a + ↑s = b + ↑s → ∃ t : S, ↑t + a = ↑t + b
  f : R → S → R
  d : R → S → S
  e : ∀ a s, ↑(d a s) + a = f a s + ↑s
  y : R
  t : S
/-- Additive Ore denominator diagram. -/
noncomputable abbrev JQAdditiveOreAssemblyInput : Type 1 :=
  JQAdditiveOreAssemblyData
noncomputable abbrev JQAdditiveOreAssemblyLaw0 (x : JQAdditiveOreAssemblyInput) : Prop := letI := x.m; ↑((AddOreLocalization.AddOreSet.mk (S := x.S) x.h x.f x.d x.e).oreSubtra x.y x.t) + x.y = (AddOreLocalization.AddOreSet.mk (S := x.S) x.h x.f x.d x.e).oreMin x.y x.t + ↑x.t
end
section
open CategoryTheory
structure JQKleeneAssemblyData where
  A : Type
  [s : IdemSemiring A]
  f : A → A
  o : ∀ a, 1 ≤ f a
  l : ∀ a, a * f a ≤ f a
  r : ∀ a, f a * a ≤ f a
  k : ∀ a b, b * a ≤ b → b * f a ≤ b
  h : ∀ a b, a * b ≤ b → f a * b ≤ b
  y : A
  z : A
  t : y * z ≤ z
/-- Kleene closure diagram. -/
noncomputable abbrev JQKleeneAssemblyInput : Type 1 :=
  JQKleeneAssemblyData
noncomputable abbrev JQKleeneAssemblyLaw0 (x : JQKleeneAssemblyInput) : Prop := letI := x.s; letI := KStar.mk x.f; let w := KleeneAlgebra.mk x.o x.l x.r x.k x.h; @KStar.kstar _ w.toKStar x.y * x.z ≤ x.z
end
section
open CategoryTheory
structure JQStrongNormalizationAssemblyData where
  A : Type
  [s : CommMonoidWithZero A]
  f : A → Aˣ
  z : f 0 = 1
  o : f 1 = 1
  k : ∀ {a : A} (u : Aˣ), a ≠ 0 → f (a * u) = u⁻¹ * f a
  h : ∀ {a b}, a ≠ 0 → b ≠ 0 → f (a * b) = f a * f b
  l : ∀ u : Aˣ, f u = u⁻¹
  y : A
  t : y ≠ 0
  u : Aˣ
/-- Multiplicative unit normalization diagram. -/
noncomputable abbrev JQStrongNormalizationAssemblyInput : Type 1 :=
  JQStrongNormalizationAssemblyData
noncomputable abbrev JQStrongNormalizationAssemblyLaw0 (x : JQStrongNormalizationAssemblyInput) : Prop := letI := x.s; letI := NormalizationMonoid.mk x.f x.z x.o x.k; let w := StrongNormalizationMonoid.mk x.h x.l; @NormalizationMonoid.normUnit _ _ w.toNormalizationMonoid (x.y * x.u) = x.u⁻¹ * x.f x.y
end
section
open CategoryTheory
structure JQNormalizedGcdAssemblyData where
  A : Type
  [m : CommMonoidWithZero A]
  [c : IsCancelMulZero A]
  [n : NormalizationMonoid A]
  f : A → A → A
  g : A → A → A
  l : ∀ a b, f a b ∣ a
  r : ∀ a b, f a b ∣ b
  h : ∀ {a b d}, a ∣ d → a ∣ b → a ∣ f d b
  t : ∀ a b, Associated (f a b * g a b) (a * b)
  z : ∀ a, g 0 a = 0
  o : ∀ a, g a 0 = 0
  p : ∀ a b, normalize (f a b) = f a b
  q : ∀ a b, normalize (g a b) = g a b
  y : A
  w : A
/-- Normalized common divisor diagram. -/
noncomputable abbrev JQNormalizedGcdAssemblyInput : Type 1 :=
  JQNormalizedGcdAssemblyData
noncomputable abbrev JQNormalizedGcdAssemblyLaw0 (x : JQNormalizedGcdAssemblyInput) : Prop := letI := x.m; letI := x.c; letI := x.n; letI := GCDMonoid.mk x.f x.g x.l x.r x.h x.t x.z x.o; let v := NormalizedGCDMonoid.mk x.p x.q; normalize (v.toGCDMonoid.gcd x.y x.w) = x.f x.y x.w
end
section
open CategoryTheory
structure JQGradedRingAssemblyData where
  A : Type
  [a : Semiring A]
  G : ℕ → AddSubmonoid A
  [m : SetLike.GradedMonoid G]
  d : A → DirectSum ℕ (fun i => ↥(G i))
  h : Function.LeftInverse (DirectSum.coeAddMonoidHom G) d
  k : Function.RightInverse (DirectSum.coeAddMonoidHom G) d
  y : A
/-- Graded ring decomposition diagram. -/
noncomputable abbrev JQGradedRingAssemblyInput : Type 1 :=
  JQGradedRingAssemblyData
noncomputable abbrev JQGradedRingAssemblyLaw0 (x : JQGradedRingAssemblyInput) : Prop := letI := x.a; letI := x.m; letI := DirectSum.Decomposition.mk (ℳ := x.G) x.d x.h x.k; let w := GradedRing.mk (𝒜 := x.G); DirectSum.coeAddMonoidHom x.G (w.toDecomposition.decompose' x.y) = x.y
end
section
open CategoryTheory
structure JQHomogeneousSubsemiringAssemblyData where
  A : Type
  [a : Semiring A]
  G : ℕ → AddSubmonoid A
  [m : GradedRing G]
  S : Subsemiring A
  h : DirectSum.SetLike.IsHomogeneous G S
  y : A
  t : y ∈ S
  i : ℕ
/-- Graded subsemiring diagram. -/
noncomputable abbrev JQHomogeneousSubsemiringAssemblyInput : Type 1 :=
  JQHomogeneousSubsemiringAssemblyData
noncomputable abbrev JQHomogeneousSubsemiringAssemblyLaw0 (x : JQHomogeneousSubsemiringAssemblyInput) : Prop := letI := x.a; letI := x.m; ((DirectSum.decompose x.G x.y) x.i).val ∈ (HomogeneousSubsemiring.mk (𝒜 := x.G) x.S x.h).toSubsemiring
end
section
open CategoryTheory
structure JQHomogeneousModuleAssemblyData where
  A : Type
  [a : Semiring A]
  G : ℕ → AddSubmonoid A
  [m : GradedRing G]
  M : Type
  [b : AddCommMonoid M]
  [u : Module A M]
  F : ℕ → AddSubmonoid M
  [d : DirectSum.Decomposition F]
  [v : SetLike.GradedSMul G F]
  S : Submodule A M
  h : S.IsHomogeneous F
  y : M
  t : y ∈ S
  i : ℕ
/-- Graded submodule diagram. -/
noncomputable abbrev JQHomogeneousModuleAssemblyInput : Type 1 :=
  JQHomogeneousModuleAssemblyData
noncomputable abbrev JQHomogeneousModuleAssemblyLaw0 (x : JQHomogeneousModuleAssemblyInput) : Prop := letI := x.a; letI := x.m; letI := x.b; letI := x.u; letI := x.d; letI := x.v; ((DirectSum.decompose x.F x.y) x.i).val ∈ (HomogeneousSubmodule.mk (𝒜 := x.G) (ℳ := x.F) x.S x.h).toSubmodule
end
/-- a Heyting algebra and a marked point -/
abbrev JBImplicationBottom : Type _ := Σ A : Type, Σ _s : HeytingAlgebra A, A
noncomputable abbrev JBImplicationBottomProperty (x : JBImplicationBottom) : Prop := by
  rcases x with ⟨A,h,x⟩
  exact letI := h; let g := @GeneralizedHeytingAlgebra.mk A _ _ (HImp.mk (fun a b : A => a ⇨ b)) (fun _ _ _ => le_himp_iff); let p := @HeytingAlgebra.mk A g _ (Compl.mk (fun a : A => a ⇨ ⊥)) (fun _ => rfl); @Compl.compl A p.toCompl x = @Compl.compl A h.toCompl x
/-- a coheyting algebra and a marked point -/
abbrev JBDifferenceTop : Type _ := Σ A : Type, Σ _s : CoheytingAlgebra A, A
noncomputable abbrev JBDifferenceTopProperty (x : JBDifferenceTop) : Prop := by
  rcases x with ⟨A,h,x⟩
  exact letI := h; let g := @GeneralizedCoheytingAlgebra.mk A _ _ _ (fun _ _ _ => sdiff_le_iff); let p := @CoheytingAlgebra.mk A g _ (HNot.mk (fun a : A => ⊤ \ a)) (fun _ => rfl); @HNot.hnot A p.toHNot x = @HNot.hnot A h.toHNot x
/-- a biheyting algebra and a marked point -/
abbrev JBResidualBiPair : Type _ := Σ A : Type, Σ _s : BiheytingAlgebra A, A
noncomputable abbrev JBResidualBiPairProperty (x : JBResidualBiPair) : Prop := by
  rcases x with ⟨A,h,x⟩
  exact letI := h; let g := @GeneralizedHeytingAlgebra.mk A _ _ (HImp.mk (fun a b : A => a ⇨ b)) (fun _ _ _ => le_himp_iff); let p := @HeytingAlgebra.mk A g _ (Compl.mk (fun a : A => a ⇨ ⊥)) (fun _ => rfl); let q := @BiheytingAlgebra.mk A p _ (fun _ _ _ => sdiff_le_iff) (HNot.mk (fun a : A => ⊤ \ a)) (fun _ => rfl); (@Compl.compl A q.toCompl x, @HNot.hnot A q.toHNot x) = (@Compl.compl A h.toCompl x, @HNot.hnot A h.toHNot x)
/-- a frame and a marked point -/
abbrev JBFrameComplement : Type _ := Σ A : Type, Σ _s : Order.Frame A, A
noncomputable abbrev JBFrameComplementProperty (x : JBFrameComplement) : Prop := by
  rcases x with ⟨A,h,x⟩
  exact letI := h; let p := @Order.Frame.mk A _ _ (fun _ _ _ => le_himp_iff) (Compl.mk (fun a : A => a ⇨ ⊥)) (fun _ => rfl); @Compl.compl A p.toCompl x = @Compl.compl A h.toCompl x
/-- a coframe and a marked point -/
abbrev JBCoframeComplement : Type _ := Σ A : Type, Σ _s : Order.Coframe A, A
noncomputable abbrev JBCoframeComplementProperty (x : JBCoframeComplement) : Prop := by
  rcases x with ⟨A,h,x⟩
  exact letI := h; let p := @Order.Coframe.mk A _ _ (fun _ _ _ => sdiff_le_iff) (HNot.mk (fun a : A => ⊤ \ a)) (fun _ => rfl); @HNot.hnot A p.toHNot x = @HNot.hnot A h.toHNot x
/-- a nonempty chain in a complete lattice -/
abbrev JBCompleteChainLUB : Type _ := Σ A : Type, Σ _s : CompleteLattice A, NonemptyChain A
noncomputable abbrev JBCompleteChainLUBProperty (x : JBCompleteChainLUB) : Prop := by
  rcases x with ⟨A,h,c⟩
  exact letI := h; let q := @ChainCompletePartialOrder.mk A _ (fun d => sSup d.carrier) (fun _ _ p => le_sSup p) (fun _ _ p => sSup_le p); IsLUB c.carrier (q.cSup c)
/-- a nonempty upward directed subset bounded above in a conditionally complete lattice -/
abbrev JBDirectedConditionalSup : Type _ := Σ A : Type, Σ _s : ConditionallyCompleteLattice A, {s : Set A // s.Nonempty ∧ BddAbove s ∧ DirectedOn (· ≤ ·) s}
noncomputable abbrev JBDirectedConditionalSupProperty (x : JBDirectedConditionalSup) : Prop := by
  rcases x with ⟨A,h,s,p,b,_u⟩
  exact letI := h; let a := @ConditionallyCompletePartialOrderSup.mk A _ _ (fun _ _ i j => isLUB_csSup i j); let q := @ConditionallyCompletePartialOrder.mk A a _ (fun _ _ i j => isGLB_csInf i j); IsLUB s (@SupSet.sSup A q.toSupSet s)
/-- a nonempty downward directed subset bounded below in a conditionally complete lattice -/
abbrev JBDirectedConditionalInf : Type _ := Σ A : Type, Σ _s : ConditionallyCompleteLattice A, {s : Set A // s.Nonempty ∧ BddBelow s ∧ DirectedOn (· ≥ ·) s}
noncomputable abbrev JBDirectedConditionalInfProperty (x : JBDirectedConditionalInf) : Prop := by
  rcases x with ⟨A,h,s,p,b,_u⟩
  exact letI := h; let q := @ConditionallyCompletePartialOrderInf.mk A _ _ (fun _ _ i j => isGLB_csInf i j); IsGLB s (@InfSet.sInf A q.toInfSet s)
/-- a sequence of one more vertex than steps with every consecutive pair in the given relation -/
abbrev JBRelationPathLength : Type _ := Σ A : Type, Σ r : SetRel A A, Σ n : ℕ, {f : Fin (n+1) → A // ∀ i : Fin n, (f i.castSucc, f i.succ) ∈ r}
noncomputable abbrev JBRelationPathLengthProperty (x : JBRelationPathLength) : Prop := by
  rcases x with ⟨A,r,n,f,h⟩
  exact (@RelSeries.mk A r n f h).length + 1 = Fintype.card (Fin (n+1))
section
structure JBGluingOpenMapsOf (E : Type) [TopologicalSpace E] where
  d : AlgebraicGeometry.LocallyRingedSpace.GlueData.{0}
  i : d.J
  j : d.J
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBGluingOpenMapsPointOf (z : JBGluingOpenMapsOf E) : E :=
  z.x
noncomputable abbrev JBGluingOpenMapsTest0Of (z : JBGluingOpenMapsOf E) : Prop :=
  AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion ((AlgebraicGeometry.LocallyRingedSpace.GlueData.mk z.d.toGlueData z.d.f_open).f z.i z.j) ∧ AlgebraicGeometry.SheafedSpace.IsOpenImmersion ((AlgebraicGeometry.SheafedSpace.GlueData.mk z.d.toSheafedSpaceGlueData.toGlueData z.d.toSheafedSpaceGlueData.f_open).f z.i z.j)
noncomputable abbrev JBGluingOpenMapsTest1Of (z : JBGluingOpenMapsOf E) : Prop :=
  AlgebraicGeometry.PresheafedSpace.IsOpenImmersion ((AlgebraicGeometry.PresheafedSpace.GlueData.mk z.d.toSheafedSpaceGlueData.toPresheafedSpaceGlueData.toGlueData z.d.toSheafedSpaceGlueData.toPresheafedSpaceGlueData.f_open).f z.i z.j) ∧ Topology.IsOpenEmbedding ((TopCat.GlueData.mk z.d.toSheafedSpaceGlueData.toPresheafedSpaceGlueData.toTopGlueData.toGlueData z.d.toSheafedSpaceGlueData.toPresheafedSpaceGlueData.toTopGlueData.f_open).f z.i z.j)
end
section
structure JBGluingTransitionsOf (E : Type) [TopologicalSpace E] where
  d : TopCat.GlueData.MkCore.{0}
  i : d.J
  j : d.J
  a : E → d.V j i
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBGluingTransitionsPointOf (z : JBGluingTransitionsOf E) : E :=
  z.x
noncomputable abbrev JBGluingTransitionsTest0Of (z : JBGluingTransitionsOf E) : Prop :=
  (TopCat.GlueData.MkCore.mk z.d.U z.d.V z.d.t z.d.V_id z.d.t_id z.d.t_inter z.d.cocycle).V z.i z.i = ⊤
noncomputable abbrev JBGluingTransitionsTest1Of (z : JBGluingTransitionsOf E) : Prop :=
  (TopCat.GlueData.MkCore.mk z.d.U z.d.V z.d.t z.d.V_id z.d.t_id z.d.t_inter z.d.cocycle).t z.i z.j (z.d.t z.j z.i (z.a z.x)) = z.a z.x
end
section
structure JBHomotopyUnitOf (E : Type) [TopologicalSpace E] where
  h : HSpace E
  x : E
  p : TopCat.Path (X := TopCat.of E) x h.e
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBHomotopyUnitPointOf (z : JBHomotopyUnitOf E) : E :=
  z.x
noncomputable abbrev JBHomotopyUnitTest0Of (z : JBHomotopyUnitOf E) : Prop :=
  (TopCat.Path.mk (X := TopCat.of E) (x := z.x) (y := z.h.e) z.p.hom z.p.hom₀ z.p.hom₁).hom 0 = z.x
noncomputable abbrev JBHomotopyUnitTest1Of (z : JBHomotopyUnitOf E) : Prop :=
  (HSpace.mk z.h.hmul z.h.e z.h.hmul_e_e z.h.eHmul z.h.hmulE).hmul ((TopCat.Path.mk (X := TopCat.of E) (x := z.x) (y := z.h.e) z.p.hom z.p.hom₀ z.p.hom₁).hom 1,(TopCat.Path.mk (X := TopCat.of E) (x := z.x) (y := z.h.e) z.p.hom z.p.hom₀ z.p.hom₁).hom 1) = z.h.e
end
section
structure JBLocalSupportPairOf (E : Type) [TopologicalSpace E] where
  P : Set E → Set E → Prop
  d : Urysohns.CU P
  u : Set E
  hu : u = d.U
  f : Function.locallyFinsuppWithin u ℝ
  x : E
  h : x ∈ d.C
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBLocalSupportPairPointOf (z : JBLocalSupportPairOf E) : E :=
  z.x
noncomputable abbrev JBLocalSupportPairTest0Of (z : JBLocalSupportPairOf E) : Prop :=
  z.x ∈ (Urysohns.CU.mk z.d.C z.d.U z.d.P_C_U z.d.closed_C z.d.open_U z.d.subset z.d.hP).U
noncomputable abbrev JBLocalSupportPairTest1Of (z : JBLocalSupportPairOf E) : Prop :=
  ∃ t ∈ nhds z.x, (t ∩ Function.support (Function.locallyFinsuppWithin.mk (U := z.u) z.f.toFun z.f.supportWithinDomain' z.f.supportLocallyFiniteWithinDomain').toFun).Finite
end
section
structure JBDeloneRadiiOf (E : Type) [MetricSpace E] where
  d : Delone.DeloneSet E
  x : E
variable {E : Type} [MetricSpace E]
noncomputable abbrev JBDeloneRadiiPointOf (z : JBDeloneRadiiOf E) : E :=
  z.x
noncomputable abbrev JBDeloneRadiiTest0Of (z : JBDeloneRadiiOf E) : Prop :=
  Metric.IsSeparated (↑z.d.packingRadius) (Delone.DeloneSet.mk z.d.carrier z.d.packingRadius z.d.packingRadius_pos z.d.isSeparated_packingRadius z.d.coveringRadius z.d.coveringRadius_pos z.d.isCover_coveringRadius).carrier
noncomputable abbrev JBDeloneRadiiTest1Of (z : JBDeloneRadiiOf E) : Prop :=
  ∃ y ∈ (Delone.DeloneSet.mk z.d.carrier z.d.packingRadius z.d.packingRadius_pos z.d.isSeparated_packingRadius z.d.coveringRadius z.d.coveringRadius_pos z.d.isCover_coveringRadius).carrier, dist z.x y ≤ z.d.coveringRadius
end
section
structure JBSquareRootGapOf (E : Type) [TopologicalSpace E] where
  s : ContinuousSqrt ℝ
  a : ℝ
  b : ℝ
  h : a ≤ b
  g : ContinuousMap E ℝ
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBSquareRootGapPointOf (z : JBSquareRootGapOf E) : E :=
  z.x
noncomputable abbrev JBSquareRootGapTest0Of (z : JBSquareRootGapOf E) : Prop :=
  z.b = z.a + (ContinuousSqrt.mk z.s.sqrt z.s.continuousOn_sqrt z.s.sqrt_nonneg z.s.sqrt_mul_sqrt).sqrt (z.a,z.b) * (ContinuousSqrt.mk z.s.sqrt z.s.continuousOn_sqrt z.s.sqrt_nonneg z.s.sqrt_mul_sqrt).sqrt (z.a,z.b)
noncomputable abbrev JBSquareRootGapTest1Of (z : JBSquareRootGapOf E) : Prop :=
  @IsOpen ℝ (TopCommRingCat.of ℝ).isTopologicalSpace (Set.Ioi z.b) ∧ IsOpen (z.g ⁻¹' Set.Ioi z.b)
end
section
structure JBPositiveUpperSetOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : PositiveContinuousLinearMap ℝ ℝ ℝ
  a : ℝ
  b : ℝ
  h : a ≤ b
  u : ClopenUpperSet ℝ
  hu : f a ∈ u
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBPositiveUpperSetPointOf (z : JBPositiveUpperSetOf E) : E :=
  z.x
noncomputable abbrev JBPositiveUpperSetTest0Of (z : JBPositiveUpperSetOf E) : Prop :=
  PositiveContinuousLinearMap.mk z.f.toPositiveLinearMap z.f.cont z.a ≤ PositiveContinuousLinearMap.mk z.f.toPositiveLinearMap z.f.cont z.b
noncomputable abbrev JBPositiveUpperSetTest1Of (z : JBPositiveUpperSetOf E) : Prop :=
  z.f z.b ∈ ClopenUpperSet.mk z.u.toClopens z.u.upper'
end
section
structure JBPicardTrajectoryOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  a : ℝ
  b : ℝ
  t : Set.Icc a b
  u : Set.Icc a b
  x : E
  r : NNReal
  L : NNReal
  f : ODE.FunSpace t x r L
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBPicardTrajectoryFirstOf (z : JBPicardTrajectoryOf E) : E :=
  ODE.FunSpace.mk (t₀ := z.t) (x₀ := z.x) (r := z.r) (L := z.L) z.f.toFun z.f.lipschitzWith z.f.mem_closedBall₀ z.u
noncomputable abbrev JBPicardTrajectorySecondOf (z : JBPicardTrajectoryOf E) : E :=
  z.f z.u
noncomputable abbrev JBPicardTrajectoryTest0Of (z : JBPicardTrajectoryOf E) : Prop :=
  ODE.FunSpace.mk (t₀ := z.t) (x₀ := z.x) (r := z.r) (L := z.L) z.f.toFun z.f.lipschitzWith z.f.mem_closedBall₀ z.t ∈ Metric.closedBall z.x z.r
end
section
structure JBIndexedPartitionOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  d : OrderedFinpartition n
  v : Fin n → E
  i : Fin d.length
  j : Fin (d.partSize i)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBIndexedPartitionFirstOf (z : JBIndexedPartitionOf E) : E :=
  z.v ((OrderedFinpartition.mk (n := z.n) z.d.length z.d.partSize z.d.partSize_pos z.d.emb z.d.emb_strictMono z.d.parts_strictMono z.d.disjoint z.d.cover).emb z.i z.j)
noncomputable abbrev JBIndexedPartitionSecondOf (z : JBIndexedPartitionOf E) : E :=
  z.v (z.d.emb z.i z.j)
noncomputable abbrev JBIndexedPartitionTest0Of (z : JBIndexedPartitionOf E) : Prop :=
  ∀ k, ∃ i, k ∈ Set.range ((OrderedFinpartition.mk (n := z.n) z.d.length z.d.partSize z.d.partSize_pos z.d.emb z.d.emb_strictMono z.d.parts_strictMono z.d.disjoint z.d.cover).emb i)
end
section
structure JBSatelliteCentersOf (E : Type) [MetricSpace E] where
  t : Besicovitch.TauPackage ℕ E
  n : ℕ
  d : Besicovitch.SatelliteConfig E n t.τ
  i : Fin n.succ
variable {E : Type} [MetricSpace E]
noncomputable abbrev JBSatelliteCentersFirstOf (z : JBSatelliteCentersOf E) : E :=
  (Besicovitch.SatelliteConfig.mk (N := z.n) (τ := (Besicovitch.TauPackage.mk z.t.toBallPackage z.t.τ z.t.one_lt_tau).τ) z.d.c z.d.r z.d.rpos z.d.h z.d.hlast z.d.inter).c z.i
noncomputable abbrev JBSatelliteCentersSecondOf (z : JBSatelliteCentersOf E) : E :=
  z.d.c z.i
noncomputable abbrev JBSatelliteCentersTest0Of (z : JBSatelliteCentersOf E) : Prop :=
  ∀ i < Fin.last z.n, dist ((Besicovitch.SatelliteConfig.mk (N := z.n) (τ := (Besicovitch.TauPackage.mk z.t.toBallPackage z.t.τ z.t.one_lt_tau).τ) z.d.c z.d.r z.d.rpos z.d.h z.d.hlast z.d.inter).c i) (z.d.c (Fin.last z.n)) ≤ z.d.r i + z.d.r (Fin.last z.n)
end
section
structure JBConstantPlotAssembliesOf (E : Type) [TopologicalSpace E] where
  d : DiffeologicalSpace E
  c : DiffeologicalSpace.CorePlotsOn E
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBConstantPlotAssembliesPointOf (z : JBConstantPlotAssembliesOf E) : E :=
  z.x
noncomputable abbrev JBConstantPlotAssembliesTest0Of (z : JBConstantPlotAssembliesOf E) : Prop :=
  (DiffeologicalSpace.CorePlotsOn.mk z.c.isPlotOn z.c.isPlotOn_congr z.c.isPlot z.c.isPlotOn_univ z.c.isPlot_const z.c.isPlotOn_reparam z.c.locality z.c.dTopology z.c.isOpen_iff_preimages_plots).isPlot (fun _ : EuclideanSpace ℝ (Fin 2) => z.x)
noncomputable abbrev JBConstantPlotAssembliesTest1Of (z : JBConstantPlotAssembliesOf E) : Prop :=
  (fun _ => z.x) ∈ (DiffeologicalSpace.mk z.d.plots z.d.constant_plots z.d.plot_reparam z.d.locality z.d.dTopology z.d.isOpen_iff_preimages_plots).plots 2
end
section
structure JBAssembledImplicitCoordinatesOf (E : Type) [TopologicalSpace E] where
  d : ImplicitFunctionData ℝ (ℝ × ℝ) ℝ ℝ
  g : ContinuousMap (ℝ × ℝ) E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBAssembledImplicitCoordinatesFirstOf (z : JBAssembledImplicitCoordinatesOf E) : E :=
  z.g ((ImplicitFunctionData.mk z.d.leftFun z.d.leftDeriv z.d.rightFun z.d.rightDeriv z.d.pt z.d.hasStrictFDerivAt_leftFun z.d.hasStrictFDerivAt_rightFun z.d.range_leftDeriv z.d.range_rightDeriv z.d.isCompl_ker).prodFun z.d.pt)
noncomputable abbrev JBAssembledImplicitCoordinatesSecondOf (z : JBAssembledImplicitCoordinatesOf E) : E :=
  z.g (z.d.leftFun z.d.pt,z.d.rightFun z.d.pt)
noncomputable abbrev JBAssembledImplicitCoordinatesTest0Of (z : JBAssembledImplicitCoordinatesOf E) : Prop :=
  (fderiv ℝ (ImplicitFunctionData.mk z.d.leftFun z.d.leftDeriv z.d.rightFun z.d.rightDeriv z.d.pt z.d.hasStrictFDerivAt_leftFun z.d.hasStrictFDerivAt_rightFun z.d.range_leftDeriv z.d.range_rightDeriv z.d.isCompl_ker).prodFun z.d.pt).IsInvertible
end
section
structure JBReconstructedHilbertFunctionsOf (E : Type) [TopologicalSpace E] where
  p : RKHS ℝ ℝ E ℝ
  r : ℝ
  x : E
  g : ContinuousMap ℝ E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBReconstructedHilbertFunctionsFirstOf (z : JBReconstructedHilbertFunctionsOf E) : E :=
  z.g ((RKHS.mk (X := E) z.p.coeCLM z.p.coeCLM_injective).coeCLM z.r z.x)
noncomputable abbrev JBReconstructedHilbertFunctionsSecondOf (z : JBReconstructedHilbertFunctionsOf E) : E :=
  z.g (z.p.coeCLM z.r z.x)
noncomputable abbrev JBReconstructedHilbertFunctionsTest0Of (z : JBReconstructedHilbertFunctionsOf E) : Prop :=
  ∀ a : ℝ, (∀ x, (RKHS.mk (X := E) z.p.coeCLM z.p.coeCLM_injective).coeCLM a x = z.p.coeCLM z.r x) → a = z.r
end
section ModActionSquare
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3374QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [a : MonoidalCategory.MonoidalLeftAction C D]
  A : C
  [u : MonObj A]
  M : CategoryTheory.Mod D A
  N : CategoryTheory.Mod D A
  t : CategoryTheory.Mod.Hom M N
abbrev JFNewCat3374QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3374QData C
open Classical in
noncomputable abbrev JFNewCat3374QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3374QInputOf C) : Prop := letI := S.m; letI := S.d; letI := S.a; letI := S.u; let q := ModObj.mk (M := S.A) (X := S.M.X) S.M.mod.smul S.M.mod.one_smul S.M.mod.mul_smul; let t := CategoryTheory.Mod.Hom.mk (M := S.M) (N := S.N) (isModHom := S.t.isModHom) S.t.hom; q.smul ≫ t.hom = S.a.actionHomRight S.A t.hom ≫ S.N.mod.smul
end ModActionSquare
section AddModActionSquare
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3375QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [a : MonoidalCategory.MonoidalLeftAction C D]
  A : C
  [u : AddMonObj A]
  M : CategoryTheory.AddMod D A
  N : CategoryTheory.AddMod D A
  t : CategoryTheory.AddMod.Hom M N
abbrev JFNewCat3375QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3375QData C
open Classical in
noncomputable abbrev JFNewCat3375QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3375QInputOf C) : Prop := letI := S.m; letI := S.d; letI := S.a; letI := S.u; let q := AddModObj.mk (M := S.A) (X := S.M.X) S.M.addMod.vadd S.M.addMod.zero_vadd S.M.addMod.add_vadd; let t := CategoryTheory.AddMod.Hom.mk (M := S.M) (N := S.N) (isAddModHom := S.t.isAddModHom) S.t.hom; q.vadd ≫ t.hom = S.a.actionHomRight S.A t.hom ≫ S.N.addMod.vadd
end AddModActionSquare
section ExactPairingTriangle
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3376QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  X : C
  Y : C
  t : ExactPairing X Y
abbrev JFNewCat3376QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3376QData C
open Classical in
noncomputable abbrev JFNewCat3376QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3376QInputOf C) : (letI := S.m; MonoidalCategoryStruct.tensorObj S.Y (MonoidalCategoryStruct.tensorUnit C) ⟶ MonoidalCategoryStruct.tensorObj (MonoidalCategoryStruct.tensorUnit C) S.Y) := letI := S.m; let t := ExactPairing.mk (X := S.X) (Y := S.Y) S.t.coevaluation' S.t.evaluation' S.t.coevaluation_evaluation' S.t.evaluation_coevaluation'; MonoidalCategoryStruct.whiskerLeft S.Y t.coevaluation' ≫ (MonoidalCategoryStruct.associator _ _ _).inv ≫ MonoidalCategoryStruct.whiskerRight t.evaluation' S.Y
open Classical in
noncomputable abbrev JFNewCat3376QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3376QInputOf C) : (letI := S.m; MonoidalCategoryStruct.tensorObj S.Y (MonoidalCategoryStruct.tensorUnit C) ⟶ MonoidalCategoryStruct.tensorObj (MonoidalCategoryStruct.tensorUnit C) S.Y) := letI := S.m; (MonoidalCategoryStruct.rightUnitor S.Y).hom ≫ (MonoidalCategoryStruct.leftUnitor S.Y).inv
end ExactPairingTriangle
section CartesianTensorProjection
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3377QData (C : Type) [Leanify.Types.SmallCategory C] where
  [t : CartesianMonoidalCategory C]
  X : C
  Y : C
  Z : C
  f : Z ⟶ X
  g : Z ⟶ Y
abbrev JFNewCat3377QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3377QData C
open Classical in
noncomputable abbrev JFNewCat3377QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3377QInputOf C) : S.Z ⟶ S.X := let r := SemiCartesianMonoidalCategory.mk (toMonoidalCategory := S.t.toMonoidalCategory) S.t.isTerminalTensorUnit S.t.fst S.t.snd S.t.fst_def S.t.snd_def; let t := CartesianMonoidalCategory.mk (toSemiCartesianMonoidalCategory := r) S.t.tensorProductIsBinaryProduct; (t.tensorProductIsBinaryProduct S.X S.Y).lift (BinaryFan.mk S.f S.g) ≫ t.fst S.X S.Y
open Classical in
noncomputable abbrev JFNewCat3377QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3377QInputOf C) : S.Z ⟶ S.X := S.f
end CartesianTensorProjection
section InternalHomTransposeInverse
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3378QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  t : MonoidalClosed C
  X : C
  Y : C
  Z : C
  f : MonoidalCategoryStruct.tensorObj X Y ⟶ Z
abbrev JFNewCat3378QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3378QData C
open Classical in
noncomputable abbrev JFNewCat3378QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3378QInputOf C) : (letI := S.m; MonoidalCategoryStruct.tensorObj S.X S.Y ⟶ S.Z) := letI := S.m; let t := MonoidalClosed.mk (C := C) (fun X => Closed.mk (X := X) (S.t.closed X).rightAdj (S.t.closed X).adj); let e := (t.closed S.X).adj.homEquiv S.Y S.Z; e.symm (e S.f)
open Classical in
noncomputable abbrev JFNewCat3378QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3378QInputOf C) : (letI := S.m; MonoidalCategoryStruct.tensorObj S.X S.Y ⟶ S.Z) := S.f
end InternalHomTransposeInverse
section CommutativeGroupInverseLaw
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3379QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : CartesianMonoidalCategory C]
  [b : BraidedCategory C]
  X : C
  t : CommGrpObj X
abbrev JFNewCat3379QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3379QData C
open Classical in
noncomputable abbrev JFNewCat3379QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3379QInputOf C) : S.X ⟶ S.X := letI := S.m; letI := S.b; let t := CommGrpObj.mk (X := S.X) (toGrpObj := S.t.toGrpObj) (toIsCommMonObj := S.t.toIsCommMonObj); CartesianMonoidalCategory.lift t.inv (𝟙 S.X) ≫ t.mul
open Classical in
noncomputable abbrev JFNewCat3379QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3379QInputOf C) : S.X ⟶ S.X := letI := S.m; letI := S.b; SemiCartesianMonoidalCategory.toUnit S.X ≫ S.t.one
end CommutativeGroupInverseLaw
section PositiveMarkovDiscard
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3380QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  t : PositiveCategory C
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFNewCat3380QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3380QData C
open Classical in
noncomputable abbrev JFNewCat3380QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3380QInputOf C) : (letI := S.m; S.X ⟶ MonoidalCategoryStruct.tensorUnit C) := letI := S.m; let d := CopyDiscardCategory.mk (toSymmetricCategory := S.t.toSymmetricCategory) (comonObj := S.t.comonObj) (isCommComonObj := S.t.isCommComonObj) S.t.copy_tensor S.t.discard_tensor S.t.copy_unit S.t.discard_unit; let k := MarkovCategory.mk (toCopyDiscardCategory := d) S.t.discard_natural; let t := PositiveCategory.mk (toMarkovCategory := k) S.t.copy_comp_natural; S.f ≫ (t.comonObj S.Y).counit
open Classical in
noncomputable abbrev JFNewCat3380QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3380QInputOf C) : (letI := S.m; S.X ⟶ MonoidalCategoryStruct.tensorUnit C) := letI := S.m; (S.t.comonObj S.X).counit
end PositiveMarkovDiscard
section LeftFractionClosureInverse
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3381QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  W : MorphismProperty C
  [h : F.IsLocalization W.multiplicativeClosure]
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
  u : W f
  v : W g
abbrev JFNewCat3381QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3381QData C
open Classical in
noncomputable abbrev JFNewCat3381QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3381QInputOf C) : Prop := letI := S.d; letI := S.h; let W := S.W; let generator := @MorphismProperty.multiplicativeClosure.of; let extend := @MorphismProperty.multiplicativeClosure.comp_of; let e := Localization.isoOfHom S.F S.W.multiplicativeClosure (S.f ≫ S.g) (@extend C _ W _ _ _ S.f S.g (@generator C _ W _ _ S.f S.u) S.v); e.hom ≫ e.inv = 𝟙 _
end LeftFractionClosureInverse
section RightFractionClosureInverse
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3382QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  W : MorphismProperty C
  [h : F.IsLocalization W.multiplicativeClosure']
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
  u : W f
  v : W g
abbrev JFNewCat3382QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3382QData C
open Classical in
noncomputable abbrev JFNewCat3382QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3382QInputOf C) : Prop := letI := S.d; letI := S.h; let W := S.W; let generator := @MorphismProperty.multiplicativeClosure'.of; let extend := @MorphismProperty.multiplicativeClosure'.of_comp; let e := Localization.isoOfHom S.F S.W.multiplicativeClosure' (S.f ≫ S.g) (@extend C _ W _ _ _ S.f S.g S.u (@generator C _ W _ _ S.g S.v)); e.hom ≫ e.inv = 𝟙 _
end RightFractionClosureInverse
section LocalRestrictionInversion
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3383QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  W : MorphismProperty C
  K : Precoverage C
  [h : F.IsLocalization (MorphismProperty.sourceLocalClosure K W)]
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Z ⟶ X
  u : W f
  R : Presieve X
  r : R ∈ K.coverings X
  v : R g
abbrev JFNewCat3383QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3383QData C
open Classical in
noncomputable abbrev JFNewCat3383QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3383QInputOf C) : Prop := letI := S.d; letI := S.h; let W := S.W; let K := S.K; let restrict := @MorphismProperty.sourceLocalClosure.comp; let generator := @MorphismProperty.sourceLocalClosure.of; let e := Localization.isoOfHom S.F (MorphismProperty.sourceLocalClosure S.K S.W) (S.g ≫ S.f) (@restrict C _ K W _ _ S.f (@generator C _ K W _ _ S.f S.u) S.R S.r _ S.g S.v); e.hom ≫ e.inv = 𝟙 _
end LocalRestrictionInversion
section LocalIsomorphismTransport
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3384QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  W : MorphismProperty C
  K : Precoverage C
  [h : F.IsLocalization (MorphismProperty.sourceLocalClosure K W)]
  X : C
  Y : C
  U : C
  V : C
  f : X ⟶ Y
  g : U ⟶ V
  e : Arrow.mk f ≅ Arrow.mk g
  R : Presieve X
  r : R ∈ K.coverings X
  u : ∀ (T : C) (a : T ⟶ X), R a → MorphismProperty.sourceLocalClosure K W (a ≫ f)
abbrev JFNewCat3384QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3384QData C
open Classical in
noncomputable abbrev JFNewCat3384QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3384QInputOf C) : Prop := letI := S.d; letI := S.h; let W := S.W; let K := S.K; let transport := @MorphismProperty.sourceLocalClosure.of_iso; let glue := @MorphismProperty.sourceLocalClosure.of_presieve; let e := Localization.isoOfHom S.F (MorphismProperty.sourceLocalClosure S.K S.W) S.g (@transport C _ K W _ _ _ _ S.f S.g S.e (@glue C _ K W _ _ S.f S.R S.r S.u)); e.hom ≫ e.inv = 𝟙 _
end LocalIsomorphismTransport
section LimitClosureTransport
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3385QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : C
  Y : C
  P : ObjectProperty C
  t : LimitPresentation D X
  h : ∀ j, P (t.diag.obj j)
  e : X ≅ Y
abbrev JFNewCat3385QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3385QData C
open Classical in
noncomputable abbrev JFNewCat3385QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3385QInputOf C) : Prop := letI := S.d; let Q := S.P.limitsClosure (fun _ : Unit => S.D); let includeObj := @ObjectProperty.limitsClosure.of_mem.{0,0,0,0,0}; let transport := @ObjectProperty.limitsClosure.of_isoClosure.{0,0,0,0,0}; let assemble := @ObjectProperty.limitsClosure.of_limitPresentation.{0,0,0,0,0}; let a : Q.FullSubcategory := ⟨S.X, @assemble C _ S.P Unit (fun _ => S.D) _ _ () S.t (fun j => @includeObj C _ S.P Unit (fun _ => S.D) _ _ (S.h j))⟩; let b : Q.FullSubcategory := ⟨S.Y, @transport C _ S.P Unit (fun _ => S.D) _ _ _ S.e a.property⟩; let e := ObjectProperty.isoMk Q (X := a) (Y := b) S.e; e.hom ≫ e.inv = 𝟙 _
end LimitClosureTransport
section ColimitClosureTransport
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3386QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : C
  Y : C
  P : ObjectProperty C
  t : ColimitPresentation D X
  h : ∀ j, P (t.diag.obj j)
  e : X ≅ Y
abbrev JFNewCat3386QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3386QData C
open Classical in
noncomputable abbrev JFNewCat3386QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3386QInputOf C) : Prop := letI := S.d; let Q := S.P.colimitsClosure (fun _ : Unit => S.D); let includeObj := @ObjectProperty.colimitsClosure.of_mem.{0,0,0,0,0}; let transport := @ObjectProperty.colimitsClosure.of_isoClosure.{0,0,0,0,0}; let assemble := @ObjectProperty.colimitsClosure.of_colimitPresentation.{0,0,0,0,0}; let a : Q.FullSubcategory := ⟨S.X, @assemble C _ S.P Unit (fun _ => S.D) _ _ () S.t (fun j => @includeObj C _ S.P Unit (fun _ => S.D) _ _ (S.h j))⟩; let b : Q.FullSubcategory := ⟨S.Y, @transport C _ S.P Unit (fun _ => S.D) _ _ _ S.e a.property⟩; let e := ObjectProperty.isoMk Q (X := a) (Y := b) S.e; e.hom ≫ e.inv = 𝟙 _
end ColimitClosureTransport
section GrothendieckPseudofunctorBaseMap
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3387QData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete C) Cat.{0,0}
  X : F.Grothendieck
  Y : F.Grothendieck
  Z : F.Grothendieck
  f : X ⟶ Y
  g : Y ⟶ Z
abbrev JFNewCat3387QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3387QData C
open Classical in
noncomputable abbrev JFNewCat3387QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3387QInputOf C) : S.X.base ⟶ S.Z.base := let X := Pseudofunctor.Grothendieck.mk (F := S.F) S.X.base S.X.fiber; let f : X ⟶ S.Y := Pseudofunctor.Grothendieck.Hom.mk (X := X) (Y := S.Y) S.f.base S.f.fiber; (f ≫ S.g).base
open Classical in
noncomputable abbrev JFNewCat3387QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3387QInputOf C) : S.X.base ⟶ S.Z.base := S.f.base ≫ S.g.base
end GrothendieckPseudofunctorBaseMap
section CoGrothendieckPseudofunctorBaseMap
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3388QData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  X : F.CoGrothendieck
  Y : F.CoGrothendieck
  Z : F.CoGrothendieck
  f : X ⟶ Y
  g : Y ⟶ Z
abbrev JFNewCat3388QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3388QData C
open Classical in
noncomputable abbrev JFNewCat3388QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3388QInputOf C) : S.X.base ⟶ S.Z.base := let X := S.X; let f : X ⟶ S.Y := Pseudofunctor.CoGrothendieck.Hom.mk (X := X) (Y := S.Y) S.f.base S.f.fiber; (f ≫ S.g).base
open Classical in
noncomputable abbrev JFNewCat3388QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3388QInputOf C) : S.X.base ⟶ S.Z.base := S.f.base ≫ S.g.base
end CoGrothendieckPseudofunctorBaseMap
section StrongLaxNaturalityInverse
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3389QData (C : Type) where
  [c : Bicategory.{0,0} C]
  D : Type
  [d : Bicategory.{0,0} D]
  F : LaxFunctor C D
  G : LaxFunctor C D
  t : Lax.StrongTrans F G
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFNewCat3389QInputOf (C : Type) := JFNewCat3389QData C
open Classical in
noncomputable abbrev JFNewCat3389QLawOf {C : Type} (S : JFNewCat3389QInputOf C) : Prop := letI := S.c; letI := S.d; let t := Lax.StrongTrans.mk (F := S.F) (G := S.G) S.t.app S.t.naturality S.t.naturality_naturality S.t.naturality_id S.t.naturality_comp; (t.naturality S.f).hom ≫ (t.naturality S.f).inv = 𝟙 _
end StrongLaxNaturalityInverse
section DescentCoalgebraMapSquare
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3390QData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  X : I → C
  Y : C
  f : ∀ i, X i ⟶ Y
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) (Bicategory.Adj Cat.{0,0})
  A : F.DescentDataAsCoalgebra f
  B : F.DescentDataAsCoalgebra f
  t : Pseudofunctor.DescentDataAsCoalgebra.Hom A B
  i : I
  j : I
abbrev JFNewCat3390QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3390QData C
open Classical in
noncomputable abbrev JFNewCat3390QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3390QInputOf C) : Prop := let A := Pseudofunctor.DescentDataAsCoalgebra.mk (F := S.F) (f := S.f) S.A.obj S.A.hom S.A.counit S.A.coassoc; let t := Pseudofunctor.DescentDataAsCoalgebra.Hom.mk (D₁ := A) (D₂ := S.B) S.t.hom S.t.comm; A.hom S.i S.j ≫ (S.F.map (S.f S.i).op.toLoc).l.toFunctor.map ((S.F.map (S.f S.j).op.toLoc).r.toFunctor.map (t.hom S.j)) = t.hom S.i ≫ S.B.hom S.i S.j
end DescentCoalgebraMapSquare
section DescentMapOverlapSquare
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3391QData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  X : I → C
  Y : C
  f : ∀ i, X i ⟶ Y
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  A : F.DescentData f
  B : F.DescentData f
  t : Pseudofunctor.DescentData.Hom A B
  i : I
  j : I
  Z : C
  q : Z ⟶ Y
  u : Z ⟶ X i
  v : Z ⟶ X j
  a : u ≫ f i = q
  b : v ≫ f j = q
abbrev JFNewCat3391QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3391QData C
open Classical in
noncomputable abbrev JFNewCat3391QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3391QInputOf C) : Prop := let A := Pseudofunctor.DescentData.mk (F := S.F) (f := S.f) S.A.obj (@S.A.hom) S.A.pullHom_hom S.A.hom_self S.A.hom_comp; let t := Pseudofunctor.DescentData.Hom.mk (D₁ := A) (D₂ := S.B) S.t.hom S.t.comm; (S.F.map S.u.op.toLoc).toFunctor.map (t.hom S.i) ≫ S.B.hom S.q S.u S.v S.a S.b = A.hom S.q S.u S.v S.a S.b ≫ (S.F.map S.v.op.toLoc).toFunctor.map (t.hom S.j)
end DescentMapOverlapSquare

section
structure JBCoreTransitionAssemblyOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  d : VectorBundleCore ℝ ℝ E ℕ
  b : ℝ
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBCoreTransitionAssemblyFirstOf (z : JBCoreTransitionAssemblyOf E) : E :=
  (VectorBundleCore.mk (R := ℝ) z.d.baseSet z.d.isOpen_baseSet z.d.indexAt z.d.mem_baseSet_at z.d.coordChange z.d.coordChange_self z.d.continuousOn_coordChange z.d.coordChange_comp).coordChange (z.d.indexAt z.b) (z.d.indexAt z.b) z.b z.x
noncomputable abbrev JBCoreTransitionAssemblySecondOf (z : JBCoreTransitionAssemblyOf E) : E :=
  (FiberBundleCore.mk z.d.toFiberBundleCore.baseSet z.d.toFiberBundleCore.isOpen_baseSet z.d.toFiberBundleCore.indexAt z.d.toFiberBundleCore.mem_baseSet_at z.d.toFiberBundleCore.coordChange z.d.toFiberBundleCore.coordChange_self z.d.toFiberBundleCore.continuousOn_coordChange z.d.toFiberBundleCore.coordChange_comp).coordChange (z.d.indexAt z.b) (z.d.indexAt z.b) z.b z.x
noncomputable abbrev JBCoreTransitionAssemblyTest0Of (z : JBCoreTransitionAssemblyOf E) : Prop :=
  (VectorBundleCore.mk (R := ℝ) z.d.baseSet z.d.isOpen_baseSet z.d.indexAt z.d.mem_baseSet_at z.d.coordChange z.d.coordChange_self z.d.continuousOn_coordChange z.d.coordChange_comp).coordChange (z.d.indexAt z.b) (z.d.indexAt z.b) z.b z.x = z.x
end
section
structure JBPrebundleAtlasAssemblyOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  d : VectorPrebundle ℝ E (Bundle.Trivial E E)
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBPrebundleAtlasAssemblyPointOf (z : JBPrebundleAtlasAssemblyOf E) : E :=
  z.x
noncomputable abbrev JBPrebundleAtlasAssemblyTest0Of (z : JBPrebundleAtlasAssemblyOf E) : Prop :=
  z.x ∈ ((VectorPrebundle.mk (R := ℝ) (F := E) (E := Bundle.Trivial E E) z.d.pretrivializationAtlas z.d.pretrivialization_linear' z.d.pretrivializationAt z.d.mem_base_pretrivializationAt z.d.pretrivialization_mem_atlas z.d.exists_coordChange z.d.totalSpaceMk_isInducing).pretrivializationAt z.x).baseSet
noncomputable abbrev JBPrebundleAtlasAssemblyTest1Of (z : JBPrebundleAtlasAssemblyOf E) : Prop :=
  z.d.pretrivializationAt z.x ∈ (FiberPrebundle.mk (F := E) (E := Bundle.Trivial E E) z.d.toFiberPrebundle.pretrivializationAtlas z.d.toFiberPrebundle.pretrivializationAt z.d.toFiberPrebundle.mem_base_pretrivializationAt z.d.toFiberPrebundle.pretrivialization_mem_atlas z.d.toFiberPrebundle.continuous_trivChange z.d.toFiberPrebundle.totalSpaceMk_isInducing).pretrivializationAtlas
end
section
structure JBTrivializationAtlasAssemblyOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  d : FiberBundle E (Bundle.Trivial E E)
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBTrivializationAtlasAssemblyPointOf (z : JBTrivializationAtlasAssemblyOf E) : E :=
  z.x
noncomputable abbrev JBTrivializationAtlasAssemblyTest0Of (z : JBTrivializationAtlasAssemblyOf E) : Prop :=
  z.x ∈ ((FiberBundle.mk (F := E) (E := Bundle.Trivial E E) z.d.totalSpaceMk_isInducing' z.d.trivializationAtlas' z.d.trivializationAt' z.d.mem_baseSet_trivializationAt' z.d.trivialization_mem_atlas').trivializationAt' z.x).baseSet
noncomputable abbrev JBTrivializationAtlasAssemblyTest1Of (z : JBTrivializationAtlasAssemblyOf E) : Prop :=
  z.d.trivializationAt' z.x ∈ (FiberBundle.mk (F := E) (E := Bundle.Trivial E E) z.d.totalSpaceMk_isInducing' z.d.trivializationAtlas' z.d.trivializationAt' z.d.mem_baseSet_trivializationAt' z.d.trivialization_mem_atlas').trivializationAtlas'
end
section
structure JBCovariantEvaluationAssemblyOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : ModelWithCorners ℝ ℝ ℝ
  s : ContMDiffSection I E 1 (Bundle.Trivial ℝ E)
  d : CovariantDerivative I E (Bundle.Trivial ℝ E)
  b : ℝ
  v : TangentSpace I b
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBCovariantEvaluationAssemblyFirstOf (z : JBCovariantEvaluationAssemblyOf E) : E :=
  (CovariantDerivative.mk (I := z.I) (F := E) (V := Bundle.Trivial ℝ E) z.d.toFun z.d.isCovariantDerivativeOnUniv).toFun (ContMDiffSection.mk (I := z.I) (F := E) (n := 1) (V := Bundle.Trivial ℝ E) z.s.toFun z.s.contMDiff_toFun).toFun z.b z.v
noncomputable abbrev JBCovariantEvaluationAssemblySecondOf (z : JBCovariantEvaluationAssemblyOf E) : E :=
  z.d.toFun z.s.toFun z.b z.v
noncomputable abbrev JBCovariantEvaluationAssemblyTest0Of (z : JBCovariantEvaluationAssemblyOf E) : Prop :=
  (CovariantDerivative.mk (I := z.I) (F := E) (V := Bundle.Trivial ℝ E) z.d.toFun z.d.isCovariantDerivativeOnUniv).toFun z.s.toFun z.b (z.v + z.v) = z.d.toFun z.s.toFun z.b z.v + z.d.toFun z.s.toFun z.b z.v
end
section
structure JBVitaliCoveringAssemblyOf (E : Type) [TopologicalSpace E] where
  μ : MeasureTheory.Measure ℝ
  d : VitaliFamily μ
  r : ContinuousMap E ℝ
  ε : ℝ
  h : 0 < ε
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBVitaliCoveringAssemblyPointOf (z : JBVitaliCoveringAssemblyOf E) : E :=
  z.x
noncomputable abbrev JBVitaliCoveringAssemblyTest0Of (z : JBVitaliCoveringAssemblyOf E) : Prop :=
  ∀ s ∈ (VitaliFamily.mk (μ := z.μ) z.d.setsAt z.d.measurableSet z.d.nonempty_interior z.d.nontrivial z.d.covering).setsAt (z.r z.x), MeasurableSet s
noncomputable abbrev JBVitaliCoveringAssemblyTest1Of (z : JBVitaliCoveringAssemblyOf E) : Prop :=
  ∃ s ∈ (VitaliFamily.mk (μ := z.μ) z.d.setsAt z.d.measurableSet z.d.nonempty_interior z.d.nontrivial z.d.covering).setsAt (z.r z.x), s ⊆ Metric.closedBall (z.r z.x) z.ε
end
section
structure JBFaceAssemblyOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  c : PointedCone ℝ E
  f : PointedCone.Face c
  x : E
  y : E
  hx : x ∈ f
  hy : y ∈ f
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBFaceAssemblyPointOf (z : JBFaceAssemblyOf E) : E :=
  z.x
noncomputable abbrev JBFaceAssemblyTest0Of (z : JBFaceAssemblyOf E) : Prop :=
  z.x + z.y ∈ PointedCone.Face.mk z.f.toSubmodule z.f.isFaceOf
noncomputable abbrev JBFaceAssemblyTest1Of (z : JBFaceAssemblyOf E) : Prop :=
  (0 : E) ∈ PointedCone.Face.mk z.f.toSubmodule z.f.isFaceOf
end
section
structure JBMultiplicativeSectionsOf (E : Type) [TopologicalSpace E] where
  F : TopCat.Presheaf CommRingCat.{0} (TopCat.of E)
  s : TopCat.Presheaf.SubmonoidPresheaf F
  u : TopologicalSpace.Opens E
  a : F.obj (Opposite.op u)
  b : F.obj (Opposite.op u)
  ha : a ∈ s.obj (Opposite.op u)
  hb : b ∈ s.obj (Opposite.op u)
  x : E
  hx : x ∈ u
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBMultiplicativeSectionsPointOf (z : JBMultiplicativeSectionsOf E) : E :=
  z.x
noncomputable abbrev JBMultiplicativeSectionsTest0Of (z : JBMultiplicativeSectionsOf E) : Prop :=
  z.a * z.b ∈ (TopCat.Presheaf.SubmonoidPresheaf.mk (F := z.F) z.s.obj z.s.map).obj (Opposite.op z.u)
noncomputable abbrev JBMultiplicativeSectionsTest1Of (z : JBMultiplicativeSectionsOf E) : Prop :=
  1 ∈ (TopCat.Presheaf.SubmonoidPresheaf.mk (F := z.F) z.s.obj z.s.map).obj (Opposite.op z.u)
end
section
structure JBProfiniteOperationsOf (E : Type) [TopologicalSpace E] where
  g : ProfiniteGrp.{0}
  h : ProfiniteAddGrp.{0}
  a : g
  b : h
  f : ContinuousMap g E
  k : ContinuousMap h E
  x : E
  hx : x = f a
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBProfiniteOperationsPointOf (z : JBProfiniteOperationsOf E) : E :=
  z.x
noncomputable abbrev JBProfiniteOperationsTest0Of (z : JBProfiniteOperationsOf E) : Prop :=
  z.f (@Mul.mul z.g (@ProfiniteGrp.mk z.g.toProfinite z.g.group z.g.isTopologicalGroup).group.toMul z.a 1) = z.x
noncomputable abbrev JBProfiniteOperationsTest1Of (z : JBProfiniteOperationsOf E) : Prop :=
  z.k (@Add.add z.h (@ProfiniteAddGrp.mk z.h.toProfinite z.h.addGroup z.h.topologicalAddGroup).addGroup.toAdd z.b 0) = z.k z.b
end
section CreatedLimitComparison
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3392QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  J : Type
  [j : Leanify.Types.SmallCategory J]
  K : J ⥤ C
  t : CreatesLimitsOfSize.{0,0} F
  A : Cone (K ⋙ F)
  h : IsLimit A
abbrev JFNewCat3392QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3392QData C
open Classical in
noncomputable abbrev JFNewCat3392QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3392QInputOf C) : Prop := letI := S.d; letI := S.j; let m := CreatesLimitsOfSize.mk (F := S.F) S.t.CreatesLimitsOfShape; let r := CreatesLimitsOfShape.mk (J := S.J) (F := S.F) (m.CreatesLimitsOfShape (J := S.J)).CreatesLimit; let v := r.CreatesLimit (K := S.K); let t := CreatesLimit.mk (K := S.K) (F := S.F) (toReflectsLimit := v.toReflectsLimit) v.lifts; let v := (t.lifts S.A S.h).validLift; v.hom ≫ v.inv = 𝟙 _
end CreatedLimitComparison
section CreatedColimitComparison
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3393QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  J : Type
  [j : Leanify.Types.SmallCategory J]
  K : J ⥤ C
  t : CreatesColimitsOfSize.{0,0} F
  A : Cocone (K ⋙ F)
  h : IsColimit A
abbrev JFNewCat3393QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3393QData C
open Classical in
noncomputable abbrev JFNewCat3393QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3393QInputOf C) : Prop := letI := S.d; letI := S.j; let m := CreatesColimitsOfSize.mk (F := S.F) S.t.CreatesColimitsOfShape; let r := CreatesColimitsOfShape.mk (J := S.J) (F := S.F) (m.CreatesColimitsOfShape (J := S.J)).CreatesColimit; let v := r.CreatesColimit (K := S.K); let t := CreatesColimit.mk (K := S.K) (F := S.F) (toReflectsColimit := v.toReflectsColimit) v.lifts; let v := (t.lifts S.A S.h).validLift; v.hom ≫ v.inv = 𝟙 _
end CreatedColimitComparison
section CreatedFiniteLimitComparison
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3394QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  J : Type
  [j : Leanify.Types.SmallCategory J]
  K : J ⥤ C
  [r : FinCategory J]
  t : CreatesFiniteLimits F
  A : Cone (K ⋙ F)
  h : IsLimit A
abbrev JFNewCat3394QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3394QData C
open Classical in
noncomputable abbrev JFNewCat3394QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3394QInputOf C) : Prop := letI := S.d; letI := S.j; letI := FinCategory.mk (J := S.J) S.r.fintypeObj S.r.fintypeHom; let m := CreatesFiniteLimits.mk (F := S.F) S.t.createsFiniteLimits; let t := (m.createsFiniteLimits S.J).CreatesLimit (K := S.K); let v := (t.lifts S.A S.h).validLift; v.hom ≫ v.inv = 𝟙 _
end CreatedFiniteLimitComparison
section CreatedFiniteColimitComparison
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3395QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  J : Type
  [j : Leanify.Types.SmallCategory J]
  K : J ⥤ C
  [r : FinCategory J]
  t : CreatesFiniteColimits F
  A : Cocone (K ⋙ F)
  h : IsColimit A
abbrev JFNewCat3395QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3395QData C
open Classical in
noncomputable abbrev JFNewCat3395QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3395QInputOf C) : Prop := letI := S.d; letI := S.j; letI := S.r; let m := CreatesFiniteColimits.mk (F := S.F) S.t.createsFiniteColimits; let t := (m.createsFiniteColimits S.J).CreatesColimit (K := S.K); let v := (t.lifts S.A S.h).validLift; v.hom ≫ v.inv = 𝟙 _
end CreatedFiniteColimitComparison
section CreatedFiniteProductComparison
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3396QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  J : Type
  [j : Fintype J]
  t : CreatesFiniteProducts F
  K : Discrete J ⥤ C
  A : Cone (K ⋙ F)
  h : IsLimit A
abbrev JFNewCat3396QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3396QData C
open Classical in
noncomputable abbrev JFNewCat3396QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3396QInputOf C) : Prop := letI := S.d; letI := S.j; let m := CreatesFiniteProducts.mk (F := S.F) S.t.creates; let t := (m.creates S.J).CreatesLimit (K := S.K); let v := (t.lifts S.A S.h).validLift; v.hom ≫ v.inv = 𝟙 _
end CreatedFiniteProductComparison
section CreatedFiniteCoproductComparison
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3397QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  J : Type
  [j : Fintype J]
  t : CreatesFiniteCoproducts F
  K : Discrete J ⥤ C
  A : Cocone (K ⋙ F)
  h : IsColimit A
abbrev JFNewCat3397QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3397QData C
open Classical in
noncomputable abbrev JFNewCat3397QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3397QInputOf C) : Prop := letI := S.d; letI := S.j; let m := CreatesFiniteCoproducts.mk (F := S.F) S.t.creates; let t := (m.creates S.J).CreatesColimit (K := S.K); let v := (t.lifts S.A S.h).validLift; v.hom ≫ v.inv = 𝟙 _
end CreatedFiniteCoproductComparison
section CreatedEqualizerComparison
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3398QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  t : Comonad.CreatesLimitOfIsCosplitPair F
  X : C
  Y : C
  f : X ⟶ Y
  g : X ⟶ Y
  [w : F.IsCosplitPair f g]
  A : Cone (parallelPair f g ⋙ F)
  h : IsLimit A
abbrev JFNewCat3398QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3398QData C
open Classical in
noncomputable abbrev JFNewCat3398QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3398QInputOf C) : Prop := letI := S.d; letI := S.w; let m := Comonad.CreatesLimitOfIsCosplitPair.mk (F := S.F) S.t.out; let t := m.out S.f S.g; let v := (t.lifts S.A S.h).validLift; v.hom ≫ v.inv = 𝟙 _
end CreatedEqualizerComparison
section CreatedCoequalizerComparison
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3399QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  t : Monad.CreatesColimitOfIsSplitPair F
  X : C
  Y : C
  f : X ⟶ Y
  g : X ⟶ Y
  [w : F.IsSplitPair f g]
  A : Cocone (parallelPair f g ⋙ F)
  h : IsColimit A
abbrev JFNewCat3399QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3399QData C
open Classical in
noncomputable abbrev JFNewCat3399QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3399QInputOf C) : Prop := letI := S.d; letI := S.w; let m := Monad.CreatesColimitOfIsSplitPair.mk (G := S.F) S.t.out; let t := m.out S.f S.g; let v := (t.lifts S.A S.h).validLift; v.hom ≫ v.inv = 𝟙 _
end CreatedCoequalizerComparison
section SymmetricMultispanSwap
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3400QData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  I : MultispanIndex (MultispanShape.prod J) C
  t : I.SymmStruct
  i : J
  j : J
abbrev JFNewCat3400QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3400QData C
open Classical in
noncomputable abbrev JFNewCat3400QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3400QInputOf C) : S.I.left (S.i,S.j) ⟶ S.I.right S.j := let t := MultispanIndex.SymmStruct.mk (I := S.I) S.t.iso S.t.iso_hom_fst S.t.iso_hom_snd S.t.fst_eq_snd; (t.iso S.i S.j).hom ≫ S.I.fst (S.j,S.i)
open Classical in
noncomputable abbrev JFNewCat3400QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3400QInputOf C) : S.I.left (S.i,S.j) ⟶ S.I.right S.j := S.I.snd (S.i,S.j)
end SymmetricMultispanSwap
section MulticospanSectionEquation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3401QData (C : Type) where
  J : MulticospanShape.{0,0}
  I : MulticospanIndex J (Type 0)
  t : I.sections
  f : C → J.R
abbrev JFNewCat3401QInputOf (C : Type) := JFNewCat3401QData C
open Classical in
noncomputable abbrev JFNewCat3401QLawOf {C : Type} (S : JFNewCat3401QInputOf C) : Prop := let t := MulticospanIndex.sections.mk (I := S.I) S.t.val S.t.property; ∀ i : C, S.I.fst (S.f i) (t.val (S.J.fst (S.f i))) = S.I.snd (S.f i) (t.val (S.J.snd (S.f i)))
end MulticospanSectionEquation
section LeftLocalizedIdentity
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3402QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  W : MorphismProperty C
  [h : F.IsLocalization W.multiplicativeClosure]
  X : C
abbrev JFNewCat3402QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3402QData C
open Classical in
noncomputable abbrev JFNewCat3402QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3402QInputOf C) : Prop := letI := S.d; letI := S.h; let identity := @MorphismProperty.multiplicativeClosure.id; let e := Localization.isoOfHom S.F S.W.multiplicativeClosure (𝟙 S.X) (@identity C _ S.W S.X); e.hom = 𝟙 _
end LeftLocalizedIdentity
section RightLocalizedIdentity
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3403QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  W : MorphismProperty C
  [h : F.IsLocalization W.multiplicativeClosure']
  X : C
abbrev JFNewCat3403QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3403QData C
open Classical in
noncomputable abbrev JFNewCat3403QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3403QInputOf C) : Prop := letI := S.d; letI := S.h; let identity := @MorphismProperty.multiplicativeClosure'.id; let e := Localization.isoOfHom S.F S.W.multiplicativeClosure' (𝟙 S.X) (@identity C _ S.W S.X); e.hom = 𝟙 _
end RightLocalizedIdentity
section PresieveImageAmalgamation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3404QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : D ⥤ C
  I : Type
  X : I → D
  Y : D
  f : ∀ i, X i ⟶ Y
  i : I
  P : Cᵒᵖ ⥤ Type
  t : P.obj (op (F.obj Y))
  x : Presieve.FamilyOfElements P (Presieve.map F (Presieve.ofArrows X f))
  h : x.IsAmalgamation t
abbrev JFNewCat3404QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3404QData C
open Classical in
noncomputable abbrev JFNewCat3404QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3404QInputOf C) : Prop := letI := S.d; let member := @Presieve.ofArrows.mk; let image := @Presieve.map.of; S.P.map (S.F.map (S.f S.i)).op S.t = S.x (S.F.map (S.f S.i)) (@image S.D _ C _ S.F S.Y (Presieve.ofArrows S.X S.f) (S.X S.i) (S.f S.i) (@member S.D _ S.Y S.I S.X S.f S.i))
end PresieveImageAmalgamation
section PresieveRefinementAmalgamation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3405QData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  X : I → C
  Y : C
  f : ∀ i, X i ⟶ Y
  i : I
  Z : I → C
  g : ∀ i, Z i ⟶ X i
  P : Cᵒᵖ ⥤ Type
  t : P.obj (op Y)
  x : Presieve.FamilyOfElements P (Presieve.bindOfArrows X f (fun i => Presieve.singleton (g i)))
  h : x.IsAmalgamation t
abbrev JFNewCat3405QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3405QData C
open Classical in
noncomputable abbrev JFNewCat3405QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3405QInputOf C) : Prop := let member := @Presieve.singleton.mk; let refineMember := @Presieve.bindOfArrows.mk; S.P.map (S.g S.i ≫ S.f S.i).op S.t = S.x (S.g S.i ≫ S.f S.i) (@refineMember C _ S.I S.Y S.X S.f (fun i => Presieve.singleton (S.g i)) S.i _ (S.g S.i) (@member C _ _ _ (S.g S.i)))
end PresieveRefinementAmalgamation
section PresievePullbackAmalgamation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3406QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  f : Y ⟶ X
  g : Z ⟶ X
  R : Presieve X
  r : R g
  [a : R.HasPullbacks f]
  P : Cᵒᵖ ⥤ Type
  t : P.obj (op Y)
  x : Presieve.FamilyOfElements P (Presieve.pullbackArrows f R)
  h : x.IsAmalgamation t
abbrev JFNewCat3406QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3406QData C
open Classical in
noncomputable abbrev JFNewCat3406QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3406QInputOf C) : Prop := letI := S.a; letI := S.R.hasPullback S.f S.r; let member := @Presieve.pullbackArrows.mk; S.P.map (pullback.snd S.g S.f).op S.t = S.x (pullback.snd S.g S.f) (@member C _ S.X S.Y S.f S.R S.a S.Z S.g S.r)
end PresievePullbackAmalgamation
section LimitMapLocalization
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3407QData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [j : Leanify.Types.SmallCategory J]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  W : MorphismProperty C
  [h : F.IsLocalization (W.limitsOfShape J)]
  A : J ⥤ C
  B : J ⥤ C
  X : Cone A
  Y : Cone B
  a : IsLimit X
  b : IsLimit Y
  f : A ⟶ B
  u : W.functorCategory J f
abbrev JFNewCat3407QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3407QData C
open Classical in
noncomputable abbrev JFNewCat3407QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3407QInputOf C) : Prop := letI := S.j; letI := S.d; letI := S.h; let induce := @MorphismProperty.limitsOfShape.mk; let e := Localization.isoOfHom S.F (S.W.limitsOfShape S.J) _ (@induce C _ S.W S.J _ S.A S.B S.X S.Y S.a S.b S.f S.u); e.hom ≫ e.inv = 𝟙 _
end LimitMapLocalization
section ColimitMapLocalization
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3408QData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [j : Leanify.Types.SmallCategory J]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  W : MorphismProperty C
  [h : F.IsLocalization (W.colimitsOfShape J)]
  A : J ⥤ C
  B : J ⥤ C
  X : Cocone A
  Y : Cocone B
  a : IsColimit X
  b : IsColimit Y
  f : A ⟶ B
  u : W.functorCategory J f
abbrev JFNewCat3408QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3408QData C
open Classical in
noncomputable abbrev JFNewCat3408QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3408QInputOf C) : Prop := letI := S.j; letI := S.d; letI := S.h; let induce := @MorphismProperty.colimitsOfShape.mk; let e := Localization.isoOfHom S.F (S.W.colimitsOfShape S.J) _ (@induce C _ S.W S.J _ S.A S.B S.X S.Y S.a S.b S.f S.u); e.hom ≫ e.inv = 𝟙 _
end ColimitMapLocalization
section KernelSubcategoryImage
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3409QData (C : Type) [Leanify.Types.SmallCategory C] where
  [z : HasZeroMorphisms C]
  W : MorphismProperty C
  X : C
  Y : C
  f : X ⟶ Y
  t : KernelFork f
  h : IsLimit t
  u : W f
  F : (W.kernels).FullSubcategory ⥤ C
abbrev JFNewCat3409QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3409QData C
open Classical in
noncomputable abbrev JFNewCat3409QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3409QInputOf C) : Prop := letI := S.z; let member := @MorphismProperty.kernels.of_isLimit; let X : (S.W.kernels).FullSubcategory := ⟨_, @member C _ S.z S.W _ _ S.f S.t S.h S.u⟩; S.F.map (𝟙 X) = 𝟙 (S.F.obj X)
end KernelSubcategoryImage
section CokernelSubcategoryImage
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3410QData (C : Type) [Leanify.Types.SmallCategory C] where
  [z : HasZeroMorphisms C]
  W : MorphismProperty C
  X : C
  Y : C
  f : X ⟶ Y
  t : CokernelCofork f
  h : IsColimit t
  u : W f
  F : (W.cokernels).FullSubcategory ⥤ C
abbrev JFNewCat3410QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3410QData C
open Classical in
noncomputable abbrev JFNewCat3410QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3410QInputOf C) : Prop := letI := S.z; let member := @MorphismProperty.cokernels.of_isColimit; let X : (S.W.cokernels).FullSubcategory := ⟨_, @member C _ S.z S.W _ _ S.f S.t S.h S.u⟩; S.F.map (𝟙 X) = 𝟙 (S.F.obj X)
end CokernelSubcategoryImage
section LimitClosureImage
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3411QData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [j : Leanify.Types.SmallCategory J]
  P : ObjectProperty C
  D : J ⥤ C
  [t : HasLimit D]
  h : ∀ j, P (D.obj j)
  F : (P.strictLimitsOfShape J).FullSubcategory ⥤ C
abbrev JFNewCat3411QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3411QData C
open Classical in
noncomputable abbrev JFNewCat3411QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3411QInputOf C) : Prop := letI := S.j; letI := S.t; let member := @ObjectProperty.strictLimitsOfShape.limit; let X : (S.P.strictLimitsOfShape S.J).FullSubcategory := ⟨_, @member C _ S.P S.J _ S.D S.t S.h⟩; S.F.map (𝟙 X) = 𝟙 (S.F.obj X)
end LimitClosureImage
section ColimitClosureImage
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3412QData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [j : Leanify.Types.SmallCategory J]
  P : ObjectProperty C
  D : J ⥤ C
  [t : HasColimit D]
  h : ∀ j, P (D.obj j)
  F : (P.strictColimitsOfShape J).FullSubcategory ⥤ C
abbrev JFNewCat3412QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3412QData C
open Classical in
noncomputable abbrev JFNewCat3412QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3412QInputOf C) : Prop := letI := S.j; letI := S.t; let member := @ObjectProperty.strictColimitsOfShape.colimit; let X : (S.P.strictColimitsOfShape S.J).FullSubcategory := ⟨_, @member C _ S.P S.J _ S.D S.t S.h⟩; S.F.map (𝟙 X) = 𝟙 (S.F.obj X)
end ColimitClosureImage
section FilteredClosureBoundImage
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3413QData (C : Type) [Leanify.Types.SmallCategory C] where
  [t : IsFilteredOrEmpty C]
  I : Type
  f : I → C
  i : I
  j : I
  u : f i ⟶ f j
  v : f i ⟶ f j
  F : ObjectProperty.FullSubcategory (((fun X => IsFiltered.filteredClosure f X) : ObjectProperty C)) ⥤ C
abbrev JFNewCat3413QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3413QData C
open Classical in
noncomputable abbrev JFNewCat3413QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3413QInputOf C) : Prop := letI := S.t; let start := @IsFiltered.filteredClosure.base; let bound := @IsFiltered.filteredClosure.max; let joint := @IsFiltered.filteredClosure.coeq; let a := @start C _ S.t S.I S.f S.i; let b := @start C _ S.t S.I S.f S.j; let X : ObjectProperty.FullSubcategory (((fun X => IsFiltered.filteredClosure S.f X) : ObjectProperty C)) := ⟨_, @bound C _ S.t S.I S.f _ _ a (@joint C _ S.t S.I S.f _ _ a b S.u S.v)⟩; S.F.map (𝟙 X) = 𝟙 (S.F.obj X)
end FilteredClosureBoundImage
section CofilteredClosureBoundImage
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3414QData (C : Type) [Leanify.Types.SmallCategory C] where
  [t : IsCofilteredOrEmpty C]
  I : Type
  f : I → C
  i : I
  j : I
  u : f i ⟶ f j
  v : f i ⟶ f j
  F : ObjectProperty.FullSubcategory (((fun X => IsCofiltered.cofilteredClosure f X) : ObjectProperty C)) ⥤ C
abbrev JFNewCat3414QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3414QData C
open Classical in
noncomputable abbrev JFNewCat3414QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3414QInputOf C) : Prop := letI := S.t; let start := @IsCofiltered.cofilteredClosure.base; let bound := @IsCofiltered.cofilteredClosure.min; let joint := @IsCofiltered.cofilteredClosure.eq; let a := @start C _ S.t S.I S.f S.i; let b := @start C _ S.t S.I S.f S.j; let X : ObjectProperty.FullSubcategory (((fun X => IsCofiltered.cofilteredClosure S.f X) : ObjectProperty C)) := ⟨_, @bound C _ S.t S.I S.f _ _ a (@joint C _ S.t S.I S.f _ _ a b S.u S.v)⟩; S.F.map (𝟙 X) = 𝟙 (S.F.obj X)
end CofilteredClosureBoundImage
section StrictObjectImageFunctor
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3415QData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  X : I → C
  i : I
  D : Type
  [d : Leanify.Types.SmallCategory D]
  G : C ⥤ D
  F : ((ObjectProperty.ofObj X).strictMap G).FullSubcategory ⥤ C
abbrev JFNewCat3415QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3415QData C
open Classical in
noncomputable abbrev JFNewCat3415QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3415QInputOf C) : Prop := letI := S.d; let member := @ObjectProperty.ofObj.mk; let transport := @ObjectProperty.strictMap.mk; let X : ((ObjectProperty.ofObj S.X).strictMap S.G).FullSubcategory := ⟨_, @transport C S.D _ _ _ S.G _ (@member C _ S.I S.X S.i)⟩; S.F.map (𝟙 X) = 𝟙 (S.F.obj X)
end StrictObjectImageFunctor
section StrictArrowImageLocalization
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3416QData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  X : I → C
  Y : I → C
  f : ∀ i, X i ⟶ Y i
  i : I
  D : Type
  [d : Leanify.Types.SmallCategory D]
  G : C ⥤ D
  F : D ⥤ C
  [h : F.IsLocalization ((MorphismProperty.ofHoms f).strictMap G)]
abbrev JFNewCat3416QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3416QData C
open Classical in
noncomputable abbrev JFNewCat3416QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3416QInputOf C) : Prop := letI := S.d; letI := S.h; let member := @MorphismProperty.ofHoms.mk; let transport := @MorphismProperty.strictMap.map; let e := Localization.isoOfHom S.F ((MorphismProperty.ofHoms S.f).strictMap S.G) _ (@transport C _ S.D _ _ S.G _ _ _ (@member C _ S.I S.X S.Y S.f S.i)); e.hom ≫ e.inv = 𝟙 _
end StrictArrowImageLocalization
section LocalizationIdentityReduction
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3417QData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  X : C
abbrev JFNewCat3417QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3417QData C
open Classical in
noncomputable abbrev JFNewCat3417QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3417QInputOf C) : Prop := let rule := @Localization.Construction.relations.id; let r := Localization.Construction.relations S.W; let f := Localization.Construction.ψ₁ S.W (𝟙 S.X); let red := @Subtype.mk _ (fun g => r f g) _ (@rule C _ S.W S.X); let Q := CategoryTheory.Quotient.functor r; Q.map f = Q.map red.val
end LocalizationIdentityReduction
section LocalizationCompositionReduction
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3418QData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
abbrev JFNewCat3418QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3418QData C
open Classical in
noncomputable abbrev JFNewCat3418QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3418QInputOf C) : Prop := let rule := @Localization.Construction.relations.comp; let r := Localization.Construction.relations S.W; let f := Localization.Construction.ψ₁ S.W (S.f ≫ S.g); let red := @Subtype.mk _ (fun g => r f g) _ (@rule C _ S.W _ _ _ S.f S.g); let Q := CategoryTheory.Quotient.functor r; Q.map f = Q.map red.val
end LocalizationCompositionReduction
section LocalizationRightInverseReduction
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3419QData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  X : C
  Y : C
  f : X ⟶ Y
  h : W f
abbrev JFNewCat3419QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3419QData C
open Classical in
noncomputable abbrev JFNewCat3419QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3419QInputOf C) : Prop := let rule := @Localization.Construction.relations.Winv₁; let r := Localization.Construction.relations S.W; let f := Localization.Construction.ψ₁ S.W S.f ≫ Localization.Construction.ψ₂ S.W S.f S.h; let red := @Subtype.mk _ (fun g => r f g) _ (@rule C _ S.W _ _ S.f S.h); let Q := CategoryTheory.Quotient.functor r; Q.map f = Q.map red.val
end LocalizationRightInverseReduction
section LocalizationLeftInverseReduction
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3420QData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  X : C
  Y : C
  f : X ⟶ Y
  h : W f
abbrev JFNewCat3420QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3420QData C
open Classical in
noncomputable abbrev JFNewCat3420QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3420QInputOf C) : Prop := let rule := @Localization.Construction.relations.Winv₂; let r := Localization.Construction.relations S.W; let f := Localization.Construction.ψ₂ S.W S.f S.h ≫ Localization.Construction.ψ₁ S.W S.f; let red := @Subtype.mk _ (fun g => r f g) _ (@rule C _ S.W _ _ S.f S.h); let Q := CategoryTheory.Quotient.functor r; Q.map f = Q.map red.val
end LocalizationLeftInverseReduction
section FreeGroupoidIdentityReduction
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3421QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
abbrev JFNewCat3421QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3421QData C
open Classical in
noncomputable abbrev JFNewCat3421QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3421QInputOf C) : Prop := let rule := @FreeGroupoid.homRel.map_id; let r := FreeGroupoid.homRel C; let f := (Quiver.FreeGroupoid.of C).map (𝟙 S.X); let red := @Subtype.mk _ (fun g => r f g) _ (@rule C _ S.X); let Q := CategoryTheory.Quotient.functor r; Q.map f = Q.map red.val
end FreeGroupoidIdentityReduction
section FreeGroupoidCompositionReduction
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3422QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
abbrev JFNewCat3422QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3422QData C
open Classical in
noncomputable abbrev JFNewCat3422QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3422QInputOf C) : Prop := let rule := @FreeGroupoid.homRel.map_comp; let r := FreeGroupoid.homRel C; let f := (Quiver.FreeGroupoid.of C).map (S.f ≫ S.g); let red := @Subtype.mk _ (fun g => r f g) _ (@rule C _ _ _ _ S.f S.g); let Q := CategoryTheory.Quotient.functor r; Q.map f = Q.map red.val
end FreeGroupoidCompositionReduction
section QuotientRelationContext
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3423QData (C : Type) [Leanify.Types.SmallCategory C] where
  r : HomRel C
  X : C
  A : C
  B : C
  Y : C
  u : X ⟶ A
  f : A ⟶ B
  g : A ⟶ B
  v : B ⟶ Y
  h : r f g
abbrev JFNewCat3423QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3423QData C
open Classical in
noncomputable abbrev JFNewCat3423QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3423QInputOf C) : Prop := let rule := @HomRel.CompClosure.intro; let p := S.u ≫ S.f ≫ S.v; let red := @Subtype.mk _ (fun q => HomRel.CompClosure S.r p q) _ (@rule C _ S.r _ _ S.A S.B S.u S.f S.g S.v S.h); let Q := CategoryTheory.Quotient.functor S.r; Q.map p = Q.map red.val
end QuotientRelationContext
section LocalizationVertexImage
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3424QData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  X : C
abbrev JFNewCat3424QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3424QData C
open Classical in
noncomputable abbrev JFNewCat3424QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3424QInputOf C) : Prop := let v : Paths (Localization.Construction.LocQuiver S.W) := Localization.Construction.LocQuiver.mk S.X; (CategoryTheory.Quotient.mk v : CategoryTheory.Quotient (Localization.Construction.relations S.W)) = S.W.Q.obj S.X
end LocalizationVertexImage
section SimplexCofaceRelation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3425QData (C : Type) [Leanify.Types.SmallCategory C] where
  F : CategoryTheory.Quotient FreeSimplexQuiver.homRel ⥤ C
  n : ℕ
  i : Fin (n + 2)
  j : Fin (n + 2)
  h : i ≤ j
abbrev JFNewCat3425QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3425QData C
open Classical in
noncomputable abbrev JFNewCat3425QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3425QInputOf C) : Prop := let rule := @FreeSimplexQuiver.homRel.δ_comp_δ; let f := (Paths.of FreeSimplexQuiver).map (FreeSimplexQuiver.Hom.δ S.i) ≫ (Paths.of FreeSimplexQuiver).map (FreeSimplexQuiver.Hom.δ S.j.succ); let red := @Subtype.mk _ (fun g => FreeSimplexQuiver.homRel f g) _ (@rule S.n S.i S.j S.h); let Q := CategoryTheory.Quotient.functor FreeSimplexQuiver.homRel; S.F.map (Q.map f) = S.F.map (Q.map red.val)
end SimplexCofaceRelation
section SimplexCodegeneracyRelation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3426QData (C : Type) [Leanify.Types.SmallCategory C] where
  F : CategoryTheory.Quotient FreeSimplexQuiver.homRel ⥤ C
  n : ℕ
  i : Fin (n + 1)
  j : Fin (n + 1)
  h : i ≤ j
abbrev JFNewCat3426QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3426QData C
open Classical in
noncomputable abbrev JFNewCat3426QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3426QInputOf C) : Prop := let rule := @FreeSimplexQuiver.homRel.σ_comp_σ; let f := (Paths.of FreeSimplexQuiver).map (FreeSimplexQuiver.Hom.σ S.i.castSucc) ≫ (Paths.of FreeSimplexQuiver).map (FreeSimplexQuiver.Hom.σ S.j); let red := @Subtype.mk _ (fun g => FreeSimplexQuiver.homRel f g) _ (@rule S.n S.i S.j S.h); let Q := CategoryTheory.Quotient.functor FreeSimplexQuiver.homRel; S.F.map (Q.map f) = S.F.map (Q.map red.val)
end SimplexCodegeneracyRelation
section SimplexFirstCancellationRelation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3427QData (C : Type) [Leanify.Types.SmallCategory C] where
  F : CategoryTheory.Quotient FreeSimplexQuiver.homRel ⥤ C
  n : ℕ
  i : Fin (n + 1)
abbrev JFNewCat3427QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3427QData C
open Classical in
noncomputable abbrev JFNewCat3427QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3427QInputOf C) : Prop := let rule := @FreeSimplexQuiver.homRel.δ_comp_σ_self; let f := (Paths.of FreeSimplexQuiver).map (FreeSimplexQuiver.Hom.δ S.i.castSucc) ≫ (Paths.of FreeSimplexQuiver).map (FreeSimplexQuiver.Hom.σ S.i); let red := @Subtype.mk _ (fun g => FreeSimplexQuiver.homRel f g) _ (@rule S.n S.i); let Q := CategoryTheory.Quotient.functor FreeSimplexQuiver.homRel; S.F.map (Q.map f) = S.F.map (Q.map red.val)
end SimplexFirstCancellationRelation
section SimplexSecondCancellationRelation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3428QData (C : Type) [Leanify.Types.SmallCategory C] where
  F : CategoryTheory.Quotient FreeSimplexQuiver.homRel ⥤ C
  n : ℕ
  i : Fin (n + 1)
abbrev JFNewCat3428QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3428QData C
open Classical in
noncomputable abbrev JFNewCat3428QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3428QInputOf C) : Prop := let rule := @FreeSimplexQuiver.homRel.δ_comp_σ_succ; let f := (Paths.of FreeSimplexQuiver).map (FreeSimplexQuiver.Hom.δ S.i.succ) ≫ (Paths.of FreeSimplexQuiver).map (FreeSimplexQuiver.Hom.σ S.i); let red := @Subtype.mk _ (fun g => FreeSimplexQuiver.homRel f g) _ (@rule S.n S.i); let Q := CategoryTheory.Quotient.functor FreeSimplexQuiver.homRel; S.F.map (Q.map f) = S.F.map (Q.map red.val)
end SimplexSecondCancellationRelation
section SimplexUpperInterchangeRelation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3429QData (C : Type) [Leanify.Types.SmallCategory C] where
  F : CategoryTheory.Quotient FreeSimplexQuiver.homRel ⥤ C
  n : ℕ
  i : Fin (n + 2)
  j : Fin (n + 1)
  h : j.castSucc < i
abbrev JFNewCat3429QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3429QData C
open Classical in
noncomputable abbrev JFNewCat3429QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3429QInputOf C) : Prop := let rule := @FreeSimplexQuiver.homRel.δ_comp_σ_of_gt; let f := (Paths.of FreeSimplexQuiver).map (FreeSimplexQuiver.Hom.δ S.i.succ) ≫ (Paths.of FreeSimplexQuiver).map (FreeSimplexQuiver.Hom.σ S.j.castSucc); let red := @Subtype.mk _ (fun g => FreeSimplexQuiver.homRel f g) _ (@rule S.n S.i S.j S.h); let Q := CategoryTheory.Quotient.functor FreeSimplexQuiver.homRel; S.F.map (Q.map f) = S.F.map (Q.map red.val)
end SimplexUpperInterchangeRelation
section SimplexLowerInterchangeRelation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3430QData (C : Type) [Leanify.Types.SmallCategory C] where
  F : CategoryTheory.Quotient FreeSimplexQuiver.homRel ⥤ C
  n : ℕ
  i : Fin (n + 2)
  j : Fin (n + 1)
  h : i ≤ j.castSucc
abbrev JFNewCat3430QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3430QData C
open Classical in
noncomputable abbrev JFNewCat3430QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3430QInputOf C) : Prop := let rule := @FreeSimplexQuiver.homRel.δ_comp_σ_of_le; let f := (Paths.of FreeSimplexQuiver).map (FreeSimplexQuiver.Hom.δ S.i.castSucc) ≫ (Paths.of FreeSimplexQuiver).map (FreeSimplexQuiver.Hom.σ S.j.succ); let red := @Subtype.mk _ (fun g => FreeSimplexQuiver.homRel f g) _ (@rule S.n S.i S.j S.h); let Q := CategoryTheory.Quotient.functor FreeSimplexQuiver.homRel; S.F.map (Q.map f) = S.F.map (Q.map red.val)
end SimplexLowerInterchangeRelation
section SimplexCofaceLocalization
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3431QData (C : Type) [Leanify.Types.SmallCategory C] where
  F : SimplexCategoryGenRel ⥤ C
  [h : F.IsLocalization SimplexCategoryGenRel.faces]
  n : ℕ
  i : Fin (n + 2)
abbrev JFNewCat3431QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3431QData C
open Classical in
noncomputable abbrev JFNewCat3431QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3431QInputOf C) : Prop := letI := S.h; let member := @SimplexCategoryGenRel.faces.δ; let e := Localization.isoOfHom S.F SimplexCategoryGenRel.faces _ (@member S.n S.i); e.hom ≫ e.inv = 𝟙 _
end SimplexCofaceLocalization
section SimplexCodegeneracyLocalization
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3432QData (C : Type) [Leanify.Types.SmallCategory C] where
  F : SimplexCategoryGenRel ⥤ C
  [h : F.IsLocalization SimplexCategoryGenRel.degeneracies]
  n : ℕ
  i : Fin (n + 1)
abbrev JFNewCat3432QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3432QData C
open Classical in
noncomputable abbrev JFNewCat3432QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3432QInputOf C) : Prop := letI := S.h; let member := @SimplexCategoryGenRel.degeneracies.σ; let e := Localization.isoOfHom S.F SimplexCategoryGenRel.degeneracies _ (@member S.n S.i); e.hom ≫ e.inv = 𝟙 _
end SimplexCodegeneracyLocalization
section PairIntersectionRestriction
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3433QData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  i : I
  j : I
  F : Pairwise I ⥤ C
abbrev JFNewCat3433QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3433QData C
open Classical in
noncomputable abbrev JFNewCat3433QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3433QInputOf C) : Prop := let f : Pairwise.pair S.i S.j ⟶ Pairwise.single S.j := Pairwise.Hom.right S.i S.j; S.F.map (Pairwise.Hom.id_pair S.i S.j ≫ f) = S.F.map (f ≫ Pairwise.Hom.id_single S.j)
end PairIntersectionRestriction
section TripleLeftFractionMiddle
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3434QData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  X : C
  Y : C
  Z : C
  f : X ⟶ Z
  g : X ⟶ Z
  h : X ⟶ Z
  s : Y ⟶ Z
  u : W s
abbrev JFNewCat3434QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3434QData C
open Classical in
noncomputable abbrev JFNewCat3434QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3434QInputOf C) : S.X ⟶ S.Z := let t : S.W.LeftFraction₃ S.X S.Y := MorphismProperty.LeftFraction₃.mk S.f S.g S.h S.s S.u; t.f'
open Classical in
noncomputable abbrev JFNewCat3434QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3434QInputOf C) : S.X ⟶ S.Z := S.g
end TripleLeftFractionMiddle
section WideInclusionArrow
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3435QData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  [t : P.IsMultiplicative]
  X : C
  Y : C
  f : X ⟶ Y
  h : P f
abbrev JFNewCat3435QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3435QData C
open Classical in
noncomputable abbrev JFNewCat3435QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3435QInputOf C) : S.X ⟶ S.Y := letI := S.t; let X : WideSubcategory S.P := WideSubcategory.mk S.X; let Y : WideSubcategory S.P := WideSubcategory.mk S.Y; let f : X ⟶ Y := InducedWideCategory.Hom.mk S.f S.h; (wideSubcategoryInclusion S.P).map f
open Classical in
noncomputable abbrev JFNewCat3435QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3435QInputOf C) : S.X ⟶ S.Y := S.f
end WideInclusionArrow
section CoreInverseArrow
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3436QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : Core C
  Y : Core C
  e : X.of ≅ Y.of
abbrev JFNewCat3436QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3436QData C
open Classical in
noncomputable abbrev JFNewCat3436QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3436QInputOf C) : S.Y.of ⟶ S.X.of := let f : S.X ⟶ S.Y := CoreHom.mk S.e; f.iso.inv
open Classical in
noncomputable abbrev JFNewCat3436QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3436QInputOf C) : S.Y.of ⟶ S.X.of := S.e.inv
end CoreInverseArrow
section CategorySquareComponent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3437QData (C : Type) [Leanify.Types.SmallCategory C] where
  T : C ⥤ C
  B : C ⥤ C
  L : C ⥤ C
  R : C ⥤ C
  e : T ⋙ R ≅ L ⋙ B
  X : C
abbrev JFNewCat3437QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3437QData C
open Classical in
noncomputable abbrev JFNewCat3437QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3437QInputOf C) : S.R.obj (S.T.obj S.X) ⟶ S.B.obj (S.L.obj S.X) := letI : CatCommSq S.T S.L S.R S.B := CatCommSq.mk S.e; (CatCommSq.iso S.T S.L S.R S.B).hom.app S.X
open Classical in
noncomputable abbrev JFNewCat3437QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3437QInputOf C) : S.R.obj (S.T.obj S.X) ⟶ S.B.obj (S.L.obj S.X) := S.e.hom.app S.X
end CategorySquareComponent
section EndofunctorActionArrow
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3438QData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ C
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFNewCat3438QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3438QData C
open Classical in
noncomputable abbrev JFNewCat3438QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3438QInputOf C) : S.F.obj S.X ⟶ S.F.obj S.Y := letI : Functorial S.F.obj := Functorial.mk S.F.map (fun {_} => S.F.map_id _) (fun {_ _ _} {_ _} => S.F.map_comp _ _); Functorial.map S.F.obj S.f
open Classical in
noncomputable abbrev JFNewCat3438QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3438QInputOf C) : S.F.obj S.X ⟶ S.F.obj S.Y := S.F.map S.f
end EndofunctorActionArrow
section ChosenLocalizationArrow
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3439QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  W : MorphismProperty C
  L : C ⥤ D
  [h : L.IsLocalization W]
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFNewCat3439QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3439QData C
open Classical in
noncomputable abbrev JFNewCat3439QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3439QInputOf C) : (letI := S.d; S.L.obj S.X ⟶ S.L.obj S.Y) := letI := S.d; letI := S.h; let t : S.W.HasLocalization := MorphismProperty.HasLocalization.mk S.L; t.L.map S.f
open Classical in
noncomputable abbrev JFNewCat3439QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3439QInputOf C) : (letI := S.d; S.L.obj S.X ⟶ S.L.obj S.Y) := letI := S.d; S.L.map S.f
end ChosenLocalizationArrow
section BipointedCarrierForgetting
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3440QData (C : Type) where
  p : TwoPointing C
abbrev JFNewCat3440QInputOf (C : Type) := JFNewCat3440QData C
open Classical in
noncomputable abbrev JFNewCat3440QLawOf {C : Type} (S : JFNewCat3440QInputOf C) : Prop := ((TwoP.mk C S.p).toBipointed : Type) = C
end BipointedCarrierForgetting
section BasedFunctionValue
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3441QData (C : Type) where
  x : C
  Y : Type
  y : Y
  f : C → Y
  h : f x = y
abbrev JFNewCat3441QInputOf (C : Type) := JFNewCat3441QData C
open Classical in
noncomputable abbrev JFNewCat3441QLawOf {C : Type} (S : JFNewCat3441QInputOf C) : Prop := let F : Pointed.mk C S.x ⟶ Pointed.mk S.Y S.y := Pointed.Hom.mk S.f S.h; F.toFun S.x = S.y
end BasedFunctionValue
section RelationArrowComposition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3442QData (C : Type) where
  Y : Type
  Z : Type
  r : SetRel C Y
  s : SetRel Y Z
abbrev JFNewCat3442QInputOf (C : Type) := JFNewCat3442QData C
open Classical in
noncomputable abbrev JFNewCat3442QLawOf {C : Type} (S : JFNewCat3442QInputOf C) : Prop := let X : RelCat := C; let Y : RelCat := S.Y; let Z : RelCat := S.Z; let f : X ⟶ Y := RelCat.Hom.ofRel S.r; let g : Y ⟶ Z := RelCat.Hom.ofRel S.s; (f ≫ g).rel = SetRel.comp S.r S.s
end RelationArrowComposition
section MatrixFamilyEntry
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3443QData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  [t : Fintype I]
  X : I → C
  i : I
abbrev JFNewCat3443QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3443QData C
open Classical in
noncomputable abbrev JFNewCat3443QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3443QInputOf C) : Prop := letI := S.t; let M : Mat_ C := Mat_.mk S.I S.X; M.X S.i = S.X S.i
end MatrixFamilyEntry
section OrderIntervalPath
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3444QData (C : Type) where
  [t : LinearOrder C]
  x : C
  y : C
  h : x ≤ y
  z : C
abbrev JFNewCat3444QInputOf (C : Type) := JFNewCat3444QData C
open Classical in
noncomputable abbrev JFNewCat3444QLawOf {C : Type} (S : JFNewCat3444QInputOf C) : Prop := letI := S.t; let p : SimplicialThickening.Path S.x S.y := SimplicialThickening.Path.mk (Set.Icc S.x S.y) ⟨le_rfl,S.h⟩ ⟨S.h,le_rfl⟩ (fun _ h => h.1) (fun _ h => h.2); S.z ∈ p.I ↔ S.x ≤ S.z ∧ S.z ≤ S.y
end OrderIntervalPath
section TransfiniteSuccessorArrow
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3445QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  T : C → C
  u : ∀ X, X ⟶ T X
abbrev JFNewCat3445QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3445QData C
open Classical in
noncomputable abbrev JFNewCat3445QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3445QInputOf C) : S.X ⟶ S.T S.X := let t := SmallObject.SuccStruct.mk S.X S.T S.u; t.toSucc t.X₀
open Classical in
noncomputable abbrev JFNewCat3445QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3445QInputOf C) : S.X ⟶ S.T S.X := S.u S.X
end TransfiniteSuccessorArrow
section ChosenEndVertex
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3446QData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [j : Leanify.Types.SmallCategory J]
  w : ∀ F : Jᵒᵖ ⥤ J ⥤ C, Wedge F
  t : ∀ F, IsLimit (w F)
  F : Jᵒᵖ ⥤ J ⥤ C
abbrev JFNewCat3446QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3446QData C
open Classical in
noncomputable abbrev JFNewCat3446QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3446QInputOf C) : Prop := letI := S.j; let data : ChosenEndsOfShape S.J C := ChosenEndsOfShape.mk S.w S.t; (data.wedge S.F).pt = (S.w S.F).pt
end ChosenEndVertex
section ChosenCoendVertex
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3447QData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [j : Leanify.Types.SmallCategory J]
  w : ∀ F : Jᵒᵖ ⥤ J ⥤ C, Cowedge F
  t : ∀ F, IsColimit (w F)
  F : Jᵒᵖ ⥤ J ⥤ C
abbrev JFNewCat3447QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3447QData C
open Classical in
noncomputable abbrev JFNewCat3447QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3447QInputOf C) : Prop := letI := S.j; let data : ChosenCoendsOfShape S.J C := ChosenCoendsOfShape.mk S.w S.t; (data.cowedge S.F).pt = (S.w S.F).pt
end ChosenCoendVertex
section PullbackPushforwardAdjunction
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3448QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  P : Over Y ⥤ Over X
  A : Over.map f ⊣ P
  Q : Over X ⥤ Over Y
  B : P ⊣ Q
  U : Over X
abbrev JFNewCat3448QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3448QData C
open Classical in
noncomputable abbrev JFNewCat3448QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3448QInputOf C) : Prop := letI : ChosenPullbacksAlong S.f := ChosenPullbacksAlong.mk S.P S.A; let t : ExponentiableMorphism S.f := ExponentiableMorphism.mk S.Q S.B; t.pushforward.obj S.U = S.Q.obj S.U
end PullbackPushforwardAdjunction
section StrictLocalizationLiftFactor
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3449QData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  D : Type
  [d : Leanify.Types.SmallCategory D]
  L : C ⥤ D
  u : W.IsInvertedBy L
  l : ∀ F : C ⥤ C, W.IsInvertedBy F → (D ⥤ C)
  a : ∀ F h, L ⋙ l F h = F
  b : ∀ F G : D ⥤ C, L ⋙ F = L ⋙ G → F = G
  F : C ⥤ C
  h : W.IsInvertedBy F
abbrev JFNewCat3449QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3449QData C
open Classical in
noncomputable abbrev JFNewCat3449QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3449QInputOf C) : Prop := letI := S.d; let t := Localization.StrictUniversalPropertyFixedTarget.mk S.u S.l S.a S.b; S.L ⋙ t.lift S.F S.h = S.F
end StrictLocalizationLiftFactor
section SubmonoidFunctorComponent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3450QData (C : Type) [Leanify.Types.SmallCategory C] where
  M : C ⥤ MonCat.{0}
  A : (X : C) → Submonoid (M.obj X)
  h : ∀ {X Y} (f : X ⟶ Y), A X ≤ Submonoid.comap (M.map f).hom (A Y)
  X : C
abbrev JFNewCat3450QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3450QData C
open Classical in
noncomputable abbrev JFNewCat3450QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3450QInputOf C) : Prop := let t : SubmonoidFunctor S.M := SubmonoidFunctor.mk S.A S.h; t.obj S.X = S.A S.X
end SubmonoidFunctorComponent

/-- a continuation and an input list -/
abbrev JBListZeroPrefix : Type _ := Turing.ToPartrec.Cont × List ℕ
noncomputable abbrev JBListZeroPrefixProperty (x : JBListZeroPrefix) : Prop := by
  rcases x with ⟨k,v⟩
  exact Turing.ToPartrec.stepNormal Turing.ToPartrec.Code.zero' k v = Turing.ToPartrec.Cfg.ret k (0::v)
/-- a continuation and a nonempty input list -/
abbrev JBListHeadSuccessor : Type _ := Turing.ToPartrec.Cont × ℕ × List ℕ
noncomputable abbrev JBListHeadSuccessorProperty (x : JBListHeadSuccessor) : Prop := by
  rcases x with ⟨k,n,v⟩
  exact Turing.ToPartrec.stepNormal Turing.ToPartrec.Code.succ k (n::v) = Turing.ToPartrec.Cfg.ret k [n+1]
/-- a continuation and a nonempty input list -/
abbrev JBListTailInstruction : Type _ := Turing.ToPartrec.Cont × ℕ × List ℕ
noncomputable abbrev JBListTailInstructionProperty (x : JBListTailInstruction) : Prop := by
  rcases x with ⟨k,n,v⟩
  exact Turing.ToPartrec.stepNormal Turing.ToPartrec.Code.tail k (n::v) = Turing.ToPartrec.Cfg.ret k v
/-- two programs, a continuation and an input list -/
abbrev JBListConsControl : Type _ := Turing.ToPartrec.Code × Turing.ToPartrec.Code × Turing.ToPartrec.Cont × List ℕ
noncomputable abbrev JBListConsControlProperty (x : JBListConsControl) : Prop := by
  rcases x with ⟨f,g,k,v⟩
  exact Turing.ToPartrec.stepNormal (Turing.ToPartrec.Code.cons f g) k v = Turing.ToPartrec.stepNormal f (Turing.ToPartrec.Cont.cons₁ g v k) v
/-- two programs, a continuation and an input list -/
abbrev JBListComposeControl : Type _ := Turing.ToPartrec.Code × Turing.ToPartrec.Code × Turing.ToPartrec.Cont × List ℕ
noncomputable abbrev JBListComposeControlProperty (x : JBListComposeControl) : Prop := by
  rcases x with ⟨f,g,k,v⟩
  exact Turing.ToPartrec.stepNormal (Turing.ToPartrec.Code.comp f g) k v = Turing.ToPartrec.stepNormal g (Turing.ToPartrec.Cont.comp f k) v
/-- a loop body, a continuation and an input list -/
abbrev JBListFixControl : Type _ := Turing.ToPartrec.Code × Turing.ToPartrec.Cont × List ℕ
noncomputable abbrev JBListFixControlProperty (x : JBListFixControl) : Prop := by
  rcases x with ⟨f,k,v⟩
  exact Turing.ToPartrec.stepNormal (Turing.ToPartrec.Code.fix f) k v = Turing.ToPartrec.stepNormal f (Turing.ToPartrec.Cont.fix f k) v
/-- two branches, a continuation and input with positive head -/
abbrev JBListCaseSuccessor : Type _ := Turing.ToPartrec.Code × Turing.ToPartrec.Code × Turing.ToPartrec.Cont × ℕ × List ℕ
noncomputable abbrev JBListCaseSuccessorProperty (x : JBListCaseSuccessor) : Prop := by
  rcases x with ⟨f,g,k,n,v⟩
  exact Turing.ToPartrec.stepNormal (Turing.ToPartrec.Code.case f g) k ((n+1)::v) = Turing.ToPartrec.stepNormal g k (n::v)
/-- a tail program, continuation, original input and returned list -/
abbrev JBListReturnHead : Type _ := Turing.ToPartrec.Code × Turing.ToPartrec.Cont × List ℕ × List ℕ
noncomputable abbrev JBListReturnHeadProperty (x : JBListReturnHead) : Prop := by
  rcases x with ⟨g,k,v,w⟩
  exact Turing.ToPartrec.stepRet (Turing.ToPartrec.Cont.cons₁ g v k) w = Turing.ToPartrec.stepNormal g (Turing.ToPartrec.Cont.cons₂ w k) v
/-- a map to words with a decoder recovering every input -/
abbrev JBWordEncodingRecovery : Type _ := Σ A : Type, Σ B : Type, Σ f : A → List B, {g : List B → Option A // ∀ x, g (f x) = some x}
noncomputable abbrev JBWordEncodingRecoveryProperty (x : JBWordEncodingRecovery) : Prop := by
  rcases x with ⟨A,B,f,g,h⟩
  exact Function.Injective (Computability.Encoding.mk f g h).encode
/-- a bijection from a type to the natural numbers -/
abbrev JBEnumerationBijection : Type _ := Σ A : Type, A ≃ ℕ
noncomputable abbrev JBEnumerationBijectionProperty (x : JBEnumerationBijection) : Prop := by
  rcases x with ⟨A,e⟩
  exact let p := @Encodable.mk A e (fun n => some (e.symm n)) (fun x => congrArg some (e.symm_apply_apply x)); let q := @Denumerable.mk A p (fun n => ⟨e.symm n, rfl, e.apply_symm_apply n⟩); ∀ n, q.decode n = some (e.symm n)
/-- terminal and nonterminal alphabets, a start symbol and finitely many rewrite rules -/
abbrev JBGrammarStartSymbol : Type _ := Σ T : Type, Σ N : Type, N × Finset (ContextFreeRule T N)
noncomputable abbrev JBGrammarStartSymbolProperty (x : JBGrammarStartSymbol) : Prop := by
  rcases x with ⟨T,N,x,r⟩
  exact (@ContextFreeGrammar.mk T N x r).initial = x
section
open CategoryTheory
structure JQCartanRealizationData where
  I : Type
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [a : Module R M]
  N : Type
  [n : AddCommGroup N]
  [b : Module R N]
  [t : Fintype I]
  [d : DecidableEq I]
  u : I → M
  v : I → N
  A : Matrix I I ℤ
  c : A.IsFiniteCartan
  p : M →ₗ[R] N →ₗ[R] R
  k : p.IsPerfPair
  h : ∀ i j, p (u i) (v j) = ↑(A i j)
  i : I
  j : I
/-- Cartan realization diagram. -/
noncomputable abbrev JQCartanRealizationInput : Type 1 :=
  JQCartanRealizationData
noncomputable abbrev JQCartanRealizationLaw0 (x : JQCartanRealizationInput) : Prop := letI := x.r; letI := x.m; letI := x.a; letI := x.n; letI := x.b; letI := x.t; letI := x.d; let w := CartanMatrix.Realisation.mk x.u x.v x.A x.c x.p x.k x.h; w.pairing (w.sRoot x.i) (w.sCoroot x.j) = ↑(x.A x.i x.j)
end
section
open CategoryTheory
structure JQRootPairingCategoryData where
  I : Type
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [a : Module R M]
  N : Type
  [n : AddCommGroup N]
  [b : Module R N]
  p : M →ₗ[R] N →ₗ[R] R
  [k : p.IsPerfPair]
  u : I ↪ M
  v : I ↪ N
  h : ∀ i, p (u i) (v i) = 2
  e : I → I ≃ I
  l : ∀ i j, u j - p (u j) (v i) • u i = u (e i j)
  s : ∀ i j, v j - p (u i) (v j) • v i = v (e i j)
  i : I
  j : I
/-- Root reflection permutation diagram. -/
noncomputable abbrev JQRootPairingCategoryInput : Type 1 :=
  JQRootPairingCategoryData
noncomputable abbrev JQRootPairingCategoryLaw0 (x : JQRootPairingCategoryInput) : Prop := letI := x.r; letI := x.m; letI := x.a; letI := x.n; letI := x.b; letI := x.k; let w := RootPairingCat.mk x.M x.N x.I (RootPairing.mk x.p x.u x.v x.h x.e x.l x.s); x.u x.j - x.p (x.u x.j) (x.v x.i) • x.u x.i = w.pairing.root (w.pairing.reflectionPerm x.i x.j)
end
section
open CategoryTheory
structure JQRootBaseAssemblyData where
  I : Type
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [a : Module R M]
  N : Type
  [n : AddCommGroup N]
  [b : Module R N]
  P : RootPairing I R M N
  s : Finset I
  u : LinearIndepOn R P.root ↑s
  v : LinearIndepOn R P.coroot ↑s
  h : ∀ i, P.root i ∈ AddSubmonoid.closure (P.root '' ↑s) ∨ -P.root i ∈ AddSubmonoid.closure (P.root '' ↑s)
  k : ∀ i, P.coroot i ∈ AddSubmonoid.closure (P.coroot '' ↑s) ∨ -P.coroot i ∈ AddSubmonoid.closure (P.coroot '' ↑s)
  i : I
/-- Simple root support diagram. -/
noncomputable abbrev JQRootBaseAssemblyInput : Type 1 :=
  JQRootBaseAssemblyData
noncomputable abbrev JQRootBaseAssemblyLaw0 (x : JQRootBaseAssemblyInput) : Prop := letI := x.r; letI := x.m; letI := x.a; letI := x.n; letI := x.b; let w := RootPairing.Base.mk (P := x.P) x.s x.u x.v x.h x.k; x.P.root x.i ∈ AddSubmonoid.closure (x.P.root '' ↑w.support) ∨ -x.P.root x.i ∈ AddSubmonoid.closure (x.P.root '' ↑w.support)
end
section
open CategoryTheory
structure JQRootFormAssemblyData where
  I : Type
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [a : Module R M]
  N : Type
  [n : AddCommGroup N]
  [b : Module R N]
  P : RootPairing I R M N
  f : LinearMap.BilinForm R M
  h : LinearMap.IsSymm f
  k : ∀ i, f (P.root i) (P.root i) ≠ 0
  o : ∀ i, LinearMap.IsOrthogonal f (P.reflection i)
  i : I
  y : M
  z : M
/-- Invariant root form diagram. -/
noncomputable abbrev JQRootFormAssemblyInput : Type 1 :=
  JQRootFormAssemblyData
noncomputable abbrev JQRootFormAssemblyLaw0 (x : JQRootFormAssemblyInput) : Prop := letI := x.r; letI := x.m; letI := x.a; letI := x.n; letI := x.b; let w := RootPairing.InvariantForm.mk (P := x.P) x.f x.h x.k x.o; w.form (x.P.reflection x.i x.y) (x.P.reflection x.i x.z) = w.form x.y x.z
end
section
open CategoryTheory
structure JQRootPositiveAssemblyData where
  I : Type
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [a : Module R M]
  N : Type
  [n : AddCommGroup N]
  [b : Module R N]
  P : RootPairing I R M N
  [v : P.IsValuedIn ℤ]
  f : LinearMap.BilinForm R M
  h : LinearMap.IsSymm f
  o : ∀ i, LinearMap.IsOrthogonal f (P.reflection i)
  k : ∀ i j, ∃ s : ℤ, algebraMap ℤ R s = f (P.root i) (P.root j)
  t : ∀ i, ∃ s : ℤ, s > 0 ∧ algebraMap ℤ R s = f (P.root i) (P.root i)
  i : I
/-- Positive root form diagram. -/
noncomputable abbrev JQRootPositiveAssemblyInput : Type 1 :=
  JQRootPositiveAssemblyData
noncomputable abbrev JQRootPositiveAssemblyLaw0 (x : JQRootPositiveAssemblyInput) : Prop := letI := x.r; letI := x.m; letI := x.a; letI := x.n; letI := x.b; letI := x.v; let w := RootPairing.RootPositiveForm.mk (P := x.P) (S := ℤ) x.f x.h x.o x.k x.t; ∃ s : ℤ, s > 0 ∧ algebraMap ℤ x.R s = w.form (x.P.root x.i) (x.P.root x.i)
end
section
open CategoryTheory
structure JQEmbeddedRootsAssemblyData where
  I : Type
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [a : Module R M]
  N : Type
  [n : AddCommGroup N]
  [b : Module R N]
  P : RootPairing I R M N
  [v : P.IsValuedIn ℤ]
  [u : P.IsReduced]
  i : I
  j : I
  h : P.pairingIn ℤ i j = -3
/-- Embedded exceptional root pair diagram. -/
noncomputable abbrev JQEmbeddedRootsAssemblyInput : Type 1 :=
  JQEmbeddedRootsAssemblyData
noncomputable abbrev JQEmbeddedRootsAssemblyLaw0 (x : JQEmbeddedRootsAssemblyInput) : Prop := letI := x.r; letI := x.m; letI := x.a; letI := x.n; letI := x.b; letI := x.v; letI := x.u; let w := RootPairing.EmbeddedG2.mk (P := x.P) x.i x.j x.h; x.P.pairingIn ℤ w.long w.short = -3
end
section
open CategoryTheory
structure JQHNNNormalFormAssemblyData where
  G : Type
  [g : Group G]
  A : Subgroup G
  B : Subgroup G
  S : ℤˣ → Set G
  k : ∀ u, Subgroup.IsComplement (↑(HNNExtension.toSubgroup A B u)) (S u)
  a : G
  w : List (ℤˣ × G)
  h : List.IsChain (fun b c => b.2 ∈ HNNExtension.toSubgroup A B b.1 → b.1 = c.1) w
  m : ∀ u v, (u,v) ∈ w → v ∈ S u
  u : ℤˣ
  y : G
/-- Stable letter transversal diagram. -/
noncomputable abbrev JQHNNNormalFormAssemblyInput : Type 1 :=
  JQHNNNormalFormAssemblyData
noncomputable abbrev JQHNNNormalFormAssemblyLaw0 (x : JQHNNNormalFormAssemblyInput) : Prop := letI := x.g; let d := HNNExtension.NormalWord.TransversalPair.mk (A := x.A) (B := x.B) x.S x.k; let w := HNNExtension.NormalWord.mk (d := d) (HNNExtension.NormalWord.ReducedWord.mk x.a x.w x.h) x.m; (x.u,x.y) ∈ w.toReducedWord.toList → x.y ∈ d.set x.u
end
section
open CategoryTheory
structure JQAmalgamTransversalAssemblyData where
  I : Type
  G : I → Type
  [g : ∀ i, Group (G i)]
  H : Type
  [m : Group H]
  p : ∀ i, H →* G i
  s : ∀ i, Set (G i)
  h : ∀ i, Function.Injective (p i)
  k : ∀ i, 1 ∈ s i
  b : ∀ i, Subgroup.IsComplement (↑(p i).range) (s i)
  w : List ((i : I) × G i)
  r : ∀ l ∈ w, l.snd ≠ 1
  c : List.IsChain (fun u v => u.fst ≠ v.fst) w
  t : H
  n : ∀ i (a : G i), ⟨i,a⟩ ∈ w → a ∈ s i
  i : I
  a : G i
/-- Amalgamated word diagram. -/
noncomputable abbrev JQAmalgamTransversalAssemblyInput : Type 1 :=
  JQAmalgamTransversalAssemblyData
noncomputable abbrev JQAmalgamTransversalAssemblyLaw0 (x : JQAmalgamTransversalAssemblyInput) : Prop := letI := x.g; letI := x.m; let d := Monoid.PushoutI.NormalWord.Transversal.mk (φ := x.p) x.h x.s x.k x.b; let u := Monoid.CoprodI.Word.mk x.w x.r x.c; let v := Monoid.PushoutI.NormalWord.mk (d := d) u x.t x.n; ⟨x.i,x.a⟩ ∈ v.toWord.toList → x.a ∈ d.set x.i
end
section
open CategoryTheory
structure JQAmalgamTailAssemblyData where
  I : Type
  G : I → Type
  [g : ∀ i, Group (G i)]
  H : Type
  [m : Group H]
  p : ∀ i, H →* G i
  d : Monoid.PushoutI.NormalWord.Transversal p
  i : I
  a : G i
  w : Monoid.CoprodI.Word G
  h : w.fstIdx ≠ some i
  n : ∀ i (b : G i), ⟨i,b⟩ ∈ w.toList → b ∈ d.set i
/-- Amalgamated word tail diagram. -/
noncomputable abbrev JQAmalgamTailAssemblyInput : Type 1 :=
  JQAmalgamTailAssemblyData
noncomputable abbrev JQAmalgamTailAssemblyLaw0 (x : JQAmalgamTailAssemblyInput) : Prop := letI := x.g; letI := x.m; let w := Monoid.PushoutI.NormalWord.Pair.mk (d := x.d) (Monoid.CoprodI.Word.Pair.mk x.a x.w x.h) x.n; w.toPair.tail.fstIdx ≠ some x.i
end
section
open CategoryTheory
structure JQPivotAssemblyData where
  I : Type
  J : Type
  R : Type
  [i : Fintype I]
  [t : LinearOrder I]
  [u : LinearOrder J]
  [r : CommRing R]
  A : Matrix I J R
  L : Matrix I I R
  e : Equiv.Perm I
  p : I → WithTop J
  h : (L * A.submatrix e id).IsPivotedBy p
  k : L.IsLowerTriangular
  b : ∀ j, L.diag j ≠ 0
  j : I
/-- Echelon factorization diagram. -/
noncomputable abbrev JQPivotAssemblyInput : Type 1 :=
  JQPivotAssemblyData
noncomputable abbrev JQPivotAssemblyLaw0 (x : JQPivotAssemblyInput) : Prop := letI := x.i; letI := x.t; letI := x.u; letI := x.r; let w := Echelon.Decomposition.mk (A := x.A) x.L x.e x.p x.h x.k x.b; w.L.diag x.j ≠ 0
end
/-- a map with a specified right inverse -/
abbrev JBSectionFiberPartition : Type _ := Σ A : Type, Σ I : Type, Σ f : A → I, {g : I → A // Function.RightInverse g f}
noncomputable abbrev JBSectionFiberPartitionProperty (x : JBSectionFiberPartition) : Prop := by
  rcases x with ⟨A,I,f,g,h⟩
  exact let q : IndexedPartition (fun i => {x | f x = i}) := IndexedPartition.mk (fun {_ _ _} a b => Eq.trans (Eq.symm a) b) g h f (fun _ => rfl); ∀ i, q.index (q.some i) = i
/-- a maximal extension of the image of a theory after adjoining constants -/
abbrev JBMaximalTheoryExtension : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ T : L.Theory, Σ A : Type, {U : (L.withConstants A).Theory // (L.lhomWithConstants A).onTheory T ⊆ U ∧ U.IsMaximal}
noncomputable abbrev JBMaximalTheoryExtensionProperty (x : JBMaximalTheoryExtension) : Prop := by
  rcases x with ⟨L,T,A,U,h,m⟩
  exact (@FirstOrder.Language.Theory.CompleteType.mk L T A U h m).toTheory = U
/-- a natural number grid weakly increasing across rows, strictly increasing down columns of the diagram and zero outside -/
abbrev JBSemistandardGrid : Type _ := Σ d : YoungDiagram, {f : ℕ → ℕ → ℕ // (∀ i j k, j < k → (i,k) ∈ d → f i j ≤ f i k) ∧ (∀ i k j, i < k → (k,j) ∈ d → f i j < f k j) ∧ (∀ i j, (i,j) ∉ d → f i j = 0)}
noncomputable abbrev JBSemistandardGridProperty (x : JBSemistandardGrid) : Prop := by
  rcases x with ⟨d,f,h,g,z⟩
  exact let q := @SemistandardYoungTableau.mk d f (fun {i j k} => h i j k) (fun {i k j} => g i k j) (fun {i j} => z i j); ∀ i j, (i+1,j) ∈ d → q.entry i j < q.entry (i+1) j
section
open CategoryTheory
structure JQValuativeAdditionAssemblyData where
  R : Type
  [r : Semiring R]
  p : R → R → Prop
  h : ∀ x y, p x y ∨ p y x
  t : ∀ {z y x}, p x y → p y z → p x z
  a : ∀ {x y z}, p x z → p y z → p (x+y) z
  m : ∀ {x y}, p x y → ∀ z, p (x*z) (y*z)
  c : ∀ {x y z}, ¬p z 0 → p (x*z) (y*z) → p x y
  n : ¬p 1 0
  b : ∀ {x y}, p (x*y) (y*x)
  u : R
  v : R
  w : R
  i : p u w
  j : p v w
/-- Valuative comparison diagram. -/
noncomputable abbrev JQValuativeAdditionAssemblyInput : Type 1 :=
  JQValuativeAdditionAssemblyData
noncomputable abbrev JQValuativeAdditionAssemblyLaw0 (x : JQValuativeAdditionAssemblyInput) : Prop := letI := x.r; let d := ValuativeRel.mk x.p x.h x.t x.a x.m x.c x.n x.b; d.vle (x.u+x.v) x.w
end
section
open CategoryTheory
structure JQEuclideanAssemblyData where
  A : Type
  [m : CommRing A]
  [n : Nontrivial A]
  q : A → A → A
  z : ∀ a, q a 0 = 0
  r : A → A → A
  h : ∀ a b, b * q a b + r a b = a
  p : A → A → Prop
  [k : WellFounded p]
  t : ∀ a {b}, b ≠ 0 → p (r a b) b
  u : ∀ a {b}, b ≠ 0 → ¬p (a*b) a
  y : A
  v : A
  s : v ≠ 0
/-- Euclidean division data diagram. -/
noncomputable abbrev JQEuclideanAssemblyInput : Type 1 :=
  JQEuclideanAssemblyData
noncomputable abbrev JQEuclideanAssemblyLaw0 (x : JQEuclideanAssemblyInput) : Prop := letI := x.m; letI := x.n; letI := x.k; let w := EuclideanDomain.mk x.q x.z x.r x.h x.p x.t x.u; x.v * w.quotient x.y x.v + w.remainder x.y x.v = x.y
noncomputable abbrev JQEuclideanAssemblyLaw1 (x : JQEuclideanAssemblyInput) : Prop := letI := x.m; letI := x.n; letI := x.k; let w := EuclideanDomain.mk x.q x.z x.r x.h x.p x.t x.u; w.r (w.remainder x.y x.v) x.v
end
section
open CategoryTheory
structure JQOrderedRoundAssemblyData where
  A : Type
  [r : Ring A]
  [o : LinearOrder A]
  f : A → ℤ
  g : A → ℤ
  h : GaloisConnection Int.cast f
  k : GaloisConnection g Int.cast
  y : A
  i : ℤ
/-- Integer rounding operation diagram. -/
noncomputable abbrev JQOrderedRoundAssemblyInput : Type 1 :=
  JQOrderedRoundAssemblyData
noncomputable abbrev JQOrderedRoundAssemblyLaw0 (x : JQOrderedRoundAssemblyInput) : Prop := letI := x.r; letI := x.o; let w := FloorRing.mk x.f x.g x.h x.k; (↑x.i ≤ x.y ↔ x.i ≤ w.floor x.y) ∧ (w.ceil x.y ≤ x.i ↔ x.y ≤ ↑x.i)
end
section
open CategoryTheory
structure JQNaturalRoundAssemblyData where
  A : Type
  [r : Semiring A]
  [o : PartialOrder A]
  f : A → ℕ
  g : A → ℕ
  h : ∀ {a}, a < 0 → f a = 0
  k : ∀ {a} {n : ℕ}, 0 ≤ a → (n ≤ f a ↔ ↑n ≤ a)
  t : GaloisConnection g Nat.cast
  y : A
  s : 0 ≤ y
  i : ℕ
/-- Natural rounding operation diagram. -/
noncomputable abbrev JQNaturalRoundAssemblyInput : Type 1 :=
  JQNaturalRoundAssemblyData
noncomputable abbrev JQNaturalRoundAssemblyLaw0 (x : JQNaturalRoundAssemblyInput) : Prop := letI := x.r; letI := x.o; let w := FloorSemiring.mk x.f x.g x.h x.k x.t; (x.i ≤ w.floor x.y ↔ ↑x.i ≤ x.y) ∧ (w.ceil x.y ≤ x.i ↔ x.y ≤ ↑x.i)
end
section
open CategoryTheory
structure JQScalarRoundAssemblyData where
  A : Type
  B : Type
  [a : AddCommMonoid A]
  [o : PartialOrder A]
  [b : AddCommMonoid B]
  [p : PartialOrder B]
  [s : SMulZeroClass A B]
  f : B → A → B
  g : B → A → B
  h : ∀ ⦃a : A⦄, 0 < a → GaloisConnection (fun x : B => a • x) (fun x => f x a)
  k : ∀ ⦃a : A⦄, 0 < a → GaloisConnection (fun x => g x a) (fun x => a • x)
  n : ∀ ⦃a⦄, a ≤ 0 → ∀ x, f x a = 0
  m : ∀ ⦃a⦄, a ≤ 0 → ∀ x, g x a = 0
  u : ∀ a, f 0 a = 0
  v : ∀ a, g 0 a = 0
  d : A
  t : 0 < d
  y : B
  z : B
/-- Rounded scalar division diagram. -/
noncomputable abbrev JQScalarRoundAssemblyInput : Type 1 :=
  JQScalarRoundAssemblyData
noncomputable abbrev JQScalarRoundAssemblyLaw0 (x : JQScalarRoundAssemblyInput) : Prop := letI := x.a; letI := x.o; letI := x.b; letI := x.p; letI := x.s; let l := FloorDiv.mk x.f x.h x.n x.u; let r := CeilDiv.mk x.g x.k x.m x.v; (x.d • x.y ≤ x.z ↔ x.y ≤ l.floorDiv x.z x.d) ∧ (r.ceilDiv x.y x.d ≤ x.z ↔ x.y ≤ x.d • x.z)
end
section
open CategoryTheory
structure JQStrongGcdAssemblyData where
  A : Type
  [a : CommMonoidWithZero A]
  [b : StrongNormalizationMonoid A]
  [c : GCDMonoid A]
  h : ∀ y z : A, normalize (gcd y z) = gcd y z
  k : ∀ y z : A, normalize (lcm y z) = lcm y z
  y : A
  z : A
/-- Strongly normalized multiple diagram. -/
noncomputable abbrev JQStrongGcdAssemblyInput : Type 1 :=
  JQStrongGcdAssemblyData
noncomputable abbrev JQStrongGcdAssemblyLaw0 (x : JQStrongGcdAssemblyInput) : Prop := letI := x.a; letI := x.b; letI := x.c; let w := StrongNormalizedGCDMonoid.mk x.h x.k; normalize (w.toGCDMonoid.lcm x.y x.z) = lcm x.y x.z
end
section
open CategoryTheory
structure JQGroupWithZeroInverseAssemblyData where
  A : Type
  [m : MonoidWithZero A]
  [i : Inv A]
  [d : Div A]
  [z : ZPow A]
  [t : Nontrivial A]
  q : ∀ a b : A, a / b = a * b⁻¹
  e : ∀ a : A, a ^ (0 : ℤ) = 1
  s : ∀ n : ℕ, ∀ a : A, a ^ (n.succ : ℤ) = a ^ (n : ℤ) * a
  b : ∀ n : ℕ, ∀ a : A, a ^ (Int.negSucc n) = (a ^ (n.succ : ℤ))⁻¹
  u : (0 : A)⁻¹ = 0
  h : ∀ a : A, a ≠ 0 → a * a⁻¹ = 1
  y : A
  w : y ≠ 0
/-- Absorbing zero inversion diagram. -/
noncomputable abbrev JQGroupWithZeroInverseAssemblyInput : Type 1 :=
  JQGroupWithZeroInverseAssemblyData
noncomputable abbrev JQGroupWithZeroInverseAssemblyLaw0 (x : JQGroupWithZeroInverseAssemblyInput) : Prop := letI := x.m; letI := x.i; letI := x.d; letI := x.z; letI := x.t; let v := GroupWithZero.mk x.q x.e x.s x.b x.u x.h; x.y * @Inv.inv _ v.toInv x.y = 1
end
section
open CategoryTheory
structure JQCommGroupWithZeroInverseAssemblyData where
  A : Type
  [m : CommMonoidWithZero A]
  [i : Inv A]
  [d : Div A]
  [z : ZPow A]
  [t : Nontrivial A]
  q : ∀ a b : A, a / b = a * b⁻¹
  e : ∀ a : A, a ^ (0 : ℤ) = 1
  s : ∀ n : ℕ, ∀ a : A, a ^ (n.succ : ℤ) = a ^ (n : ℤ) * a
  b : ∀ n : ℕ, ∀ a : A, a ^ (Int.negSucc n) = (a ^ (n.succ : ℤ))⁻¹
  u : (0 : A)⁻¹ = 0
  h : ∀ a : A, a ≠ 0 → a * a⁻¹ = 1
  a : A
  y : A
  w : y ≠ 0
/-- Commutative absorbing zero inversion diagram. -/
noncomputable abbrev JQCommGroupWithZeroInverseAssemblyInput : Type 1 :=
  JQCommGroupWithZeroInverseAssemblyData
noncomputable abbrev JQCommGroupWithZeroInverseAssemblyLaw0 (x : JQCommGroupWithZeroInverseAssemblyInput) : Prop := letI := x.m; letI := x.i; letI := x.d; letI := x.z; letI := x.t; let v := CommGroupWithZero.mk x.q x.e x.s x.b x.u x.h; @Div.div _ v.toDiv x.a x.y = x.a * x.y⁻¹
end
section
open CategoryTheory
structure JQDivisionSemiringInverseAssemblyData where
  A : Type
  [m : Semiring A]
  [i : Inv A]
  [d : Div A]
  [z : ZPow A]
  [t : Nontrivial A]
  q : ∀ a b : A, a / b = a * b⁻¹
  e : ∀ a : A, a ^ (0 : ℤ) = 1
  s : ∀ n : ℕ, ∀ a : A, a ^ (n.succ : ℤ) = a ^ (n : ℤ) * a
  b : ∀ n : ℕ, ∀ a : A, a ^ (Int.negSucc n) = (a ^ (n.succ : ℤ))⁻¹
  u : (0 : A)⁻¹ = 0
  h : ∀ a : A, a ≠ 0 → a * a⁻¹ = 1
  [p : NNRatCast A]
  k : ∀ v : NNRat, (v : A) = (v.num : A) / v.den
  f : NNRat → A → A
  l : ∀ v a, f v a = (v : A) * a
  a : NNRat
  y : A
/-- Division semiring inversion diagram. -/
noncomputable abbrev JQDivisionSemiringInverseAssemblyInput : Type 1 :=
  JQDivisionSemiringInverseAssemblyData
noncomputable abbrev JQDivisionSemiringInverseAssemblyLaw0 (x : JQDivisionSemiringInverseAssemblyInput) : Prop := letI := x.m; letI := x.i; letI := x.d; letI := x.z; letI := x.t; letI := x.p; let v := DivisionSemiring.mk x.q x.e x.s x.b x.u x.h x.k x.f x.l; v.nnqsmul x.a x.y = (x.a : x.A) * x.y
end
section
open CategoryTheory
structure JQSemifieldInverseAssemblyData where
  A : Type
  [m : CommSemiring A]
  [i : Inv A]
  [d : Div A]
  [z : ZPow A]
  [t : Nontrivial A]
  q : ∀ a b : A, a / b = a * b⁻¹
  e : ∀ a : A, a ^ (0 : ℤ) = 1
  s : ∀ n : ℕ, ∀ a : A, a ^ (n.succ : ℤ) = a ^ (n : ℤ) * a
  b : ∀ n : ℕ, ∀ a : A, a ^ (Int.negSucc n) = (a ^ (n.succ : ℤ))⁻¹
  u : (0 : A)⁻¹ = 0
  h : ∀ a : A, a ≠ 0 → a * a⁻¹ = 1
  [p : NNRatCast A]
  k : ∀ v : NNRat, (v : A) = (v.num : A) / v.den
  f : NNRat → A → A
  l : ∀ v a, f v a = (v : A) * a
  a : ℕ
  y : A
  w : y ≠ 0
/-- Semifield inversion diagram. -/
noncomputable abbrev JQSemifieldInverseAssemblyInput : Type 1 :=
  JQSemifieldInverseAssemblyData
noncomputable abbrev JQSemifieldInverseAssemblyLaw0 (x : JQSemifieldInverseAssemblyInput) : Prop := letI := x.m; letI := x.i; letI := x.d; letI := x.z; letI := x.t; letI := x.p; let v := Semifield.mk x.q x.e x.s x.b x.u x.h x.k x.f x.l; @Inv.inv _ v.toInv (x.y ^ (x.a.succ : ℤ)) = x.y ^ Int.negSucc x.a
end
section
open CategoryTheory
structure JQDivisionRingInverseAssemblyData where
  A : Type
  [m : Ring A]
  [i : Inv A]
  [d : Div A]
  [z : ZPow A]
  [t : Nontrivial A]
  q : ∀ a b : A, a / b = a * b⁻¹
  e : ∀ a : A, a ^ (0 : ℤ) = 1
  s : ∀ n : ℕ, ∀ a : A, a ^ (n.succ : ℤ) = a ^ (n : ℤ) * a
  b : ∀ n : ℕ, ∀ a : A, a ^ (Int.negSucc n) = (a ^ (n.succ : ℤ))⁻¹
  u : (0 : A)⁻¹ = 0
  h : ∀ a : A, a ≠ 0 → a * a⁻¹ = 1
  [p : NNRatCast A]
  k : ∀ v : NNRat, (v : A) = (v.num : A) / v.den
  f : NNRat → A → A
  l : ∀ v a, f v a = (v : A) * a
  [r : RatCast A]
  c : ∀ v : ℚ, (v : A) = (v.num : A) / v.den
  g : ℚ → A → A
  o : ∀ v a, g v a = (v : A) * a
  a : ℚ
  y : A
/-- Division ring inversion diagram. -/
noncomputable abbrev JQDivisionRingInverseAssemblyInput : Type 1 :=
  JQDivisionRingInverseAssemblyData
noncomputable abbrev JQDivisionRingInverseAssemblyLaw0 (x : JQDivisionRingInverseAssemblyInput) : Prop := letI := x.m; letI := x.i; letI := x.d; letI := x.z; letI := x.t; letI := x.p; letI := x.r; let v := DivisionRing.mk x.q x.e x.s x.b x.h x.u x.k x.f x.l x.c x.g x.o; v.qsmul x.a x.y = (x.a : x.A) * x.y
end
section
open CategoryTheory
structure JQRingNonassociativeAssemblyData where
  A : Type
  [s : NonUnitalNonAssocRing A]
  [o : One A]
  [n : NatCast A]
  l : ∀ a : A, 1 * a = a
  r : ∀ a : A, a * 1 = a
  z : ((0 : ℕ) : A) = 0
  k : ∀ i : ℕ, (i.succ : A) = (i : A) + 1
  [t : IntCast A]
  f : ∀ i : ℕ, ((i : ℤ) : A) = (i : A)
  g : ∀ i : ℕ, ((Int.negSucc i) : A) = -(i.succ : A)
  h : ∀ a b : A, a * b = b * a
  y : A
  w : A
/-- Commutative nonassociative ring diagram. -/
noncomputable abbrev JQRingNonassociativeAssemblyInput : Type 1 :=
  JQRingNonassociativeAssemblyData
noncomputable abbrev JQRingNonassociativeAssemblyLaw0 (x : JQRingNonassociativeAssemblyInput) : Prop := letI := x.s; letI := x.o; letI := x.n; letI := x.t; letI := NonAssocRing.mk x.l x.r x.z x.k x.f x.g; let v := NonAssocCommRing.mk x.h; @Mul.mul _ v.toMul x.y x.w = x.w * x.y
end
section
open CategoryTheory
structure JQSemiringNonassociativeAssemblyData where
  A : Type
  [s : NonUnitalNonAssocSemiring A]
  [o : One A]
  [n : NatCast A]
  l : ∀ a : A, 1 * a = a
  r : ∀ a : A, a * 1 = a
  z : ((0 : ℕ) : A) = 0
  k : ∀ i : ℕ, (i.succ : A) = (i : A) + 1
  h : ∀ a b : A, a * b = b * a
  y : A
  w : A
/-- Commutative nonassociative semiring diagram. -/
noncomputable abbrev JQSemiringNonassociativeAssemblyInput : Type 1 :=
  JQSemiringNonassociativeAssemblyData
noncomputable abbrev JQSemiringNonassociativeAssemblyLaw0 (x : JQSemiringNonassociativeAssemblyInput) : Prop := letI := x.s; letI := x.o; letI := x.n; letI := NonAssocSemiring.mk x.l x.r x.z x.k; let v := NonAssocCommSemiring.mk x.h; @Mul.mul _ v.toMul x.y x.w = x.w * x.y
end
section
open CategoryTheory
structure JQRingFromSemiringAssemblyData where
  A : Type
  [s : Semiring A]
  [n : Neg A]
  [b : Sub A]
  [z : ZSMul A]
  [t : IntCast A]
  h : ∀ a b : A, a - b = a + -b
  k : ∀ a : A, (0 : ℤ) • a = 0
  l : ∀ i : ℕ, ∀ a : A, (i.succ : ℤ) • a = (i : ℤ) • a + a
  o : ∀ i : ℕ, ∀ a : A, Int.negSucc i • a = -((i.succ : ℤ) • a)
  p : ∀ a : A, -a + a = 0
  f : ∀ i : ℕ, ((i : ℤ) : A) = (i : A)
  g : ∀ i : ℕ, ((Int.negSucc i) : A) = -(i.succ : A)
  y : A
/-- Semiring additive inverse diagram. -/
noncomputable abbrev JQRingFromSemiringAssemblyInput : Type 1 :=
  JQRingFromSemiringAssemblyData
noncomputable abbrev JQRingFromSemiringAssemblyLaw0 (x : JQRingFromSemiringAssemblyInput) : Prop := letI := x.s; letI := x.n; letI := x.b; letI := x.z; letI := x.t; let v := Ring.mk x.h x.k x.l x.o x.p x.f x.g; @Neg.neg _ v.toNeg x.y + x.y = 0
end
section
open CategoryTheory
structure JQAntidiagonalAssemblyData where
  A : Type
  [a : Add A]
  [m : Mul A]
  f : A → Finset (A × A)
  g : A → Finset (A × A)
  h : ∀ {n} {p : A × A}, p ∈ f n ↔ p.1 + p.2 = n
  k : ∀ {n} {p : A × A}, p ∈ g n ↔ p.1 * p.2 = n
  y : A
  z : A
/-- Finite decomposition table. -/
noncomputable abbrev JQAntidiagonalAssemblyInput : Type 1 :=
  JQAntidiagonalAssemblyData
noncomputable abbrev JQAntidiagonalAssemblyLaw0 (x : JQAntidiagonalAssemblyInput) : Prop := letI := x.a; letI := x.m; let w := Finset.HasAntidiagonal.mk x.f x.h; (x.y,x.z) ∈ w.antidiagonal (x.y+x.z)
noncomputable abbrev JQAntidiagonalAssemblyLaw1 (x : JQAntidiagonalAssemblyInput) : Prop := letI := x.a; letI := x.m; let w := Finset.HasMulAntidiagonal.mk x.g x.k; (x.y,x.z) ∈ w.mulAntidiagonal (x.y*x.z)
end
section
open CategoryTheory
structure JQNeighborOrderAssemblyData where
  A : Type
  [p : Preorder A]
  [u : Add A]
  [v : Sub A]
  [o : One A]
  [s : SuccOrder A]
  [t : PredOrder A]
  h : ∀ y : A, SuccOrder.succ y = y + 1
  k : ∀ y : A, PredOrder.pred y = y - 1
  y : A
/-- Arithmetic neighbor diagram. -/
noncomputable abbrev JQNeighborOrderAssemblyInput : Type 1 :=
  JQNeighborOrderAssemblyData
noncomputable abbrev JQNeighborOrderAssemblyLaw0 (x : JQNeighborOrderAssemblyInput) : Prop := letI := x.p; letI := x.u; letI := x.v; letI := x.o; letI := x.s; letI := x.t; let l := PredSubOrder.mk x.k; let r := SuccAddOrder.mk x.h; l.toPredOrder.pred x.y = x.y - 1 ∧ r.toSuccOrder.succ x.y = x.y + 1
end
section
open CategoryTheory
structure JQTopOrderedMonoidAssemblyData where
  A : Type
  [a : AddCommMonoid A]
  [l : LinearOrder A]
  [o : IsOrderedAddMonoid A]
  [t : OrderTop A]
  h : ∀ x : A, ⊤ + x = ⊤
  k : ∀ ⦃x : A⦄, x ≠ ⊤ → IsAddLeftRegular x
  y : A
/-- Absorbing top addition diagram. -/
noncomputable abbrev JQTopOrderedMonoidAssemblyInput : Type 1 :=
  JQTopOrderedMonoidAssemblyData
noncomputable abbrev JQTopOrderedMonoidAssemblyLaw0 (x : JQTopOrderedMonoidAssemblyInput) : Prop := letI := x.a; letI := x.l; letI := x.o; letI := x.t; let w := LinearOrderedAddCommMonoidWithTop.mk x.h x.k; @Add.add _ w.toAdd ⊤ x.y = ⊤
end
section
open CategoryTheory
structure JQTopOrderedGroupAssemblyData where
  A : Type
  [a : AddCommMonoid A]
  [l : LinearOrder A]
  [o : IsOrderedAddMonoid A]
  [t : OrderTop A]
  h : ∀ x : A, ⊤ + x = ⊤
  [n : Neg A]
  [d : Sub A]
  [s : ZSMul A]
  [b : Nontrivial A]
  p : ∀ a b : A, a - b = a + -b
  k : ∀ a : A, (0 : ℤ) • a = 0
  j : ∀ i : ℕ, ∀ a : A, (i.succ : ℤ) • a = (i : ℤ) • a + a
  u : ∀ i : ℕ, ∀ a : A, Int.negSucc i • a = -((i.succ : ℤ) • a)
  f : -(⊤ : A) = ⊤
  g : ∀ ⦃y : A⦄, y ≠ ⊤ → y + -y = 0
  y : A
  r : y ≠ ⊤
/-- Finite value cancellation diagram. -/
noncomputable abbrev JQTopOrderedGroupAssemblyInput : Type 1 :=
  JQTopOrderedGroupAssemblyData
noncomputable abbrev JQTopOrderedGroupAssemblyLaw0 (x : JQTopOrderedGroupAssemblyInput) : Prop := letI := x.a; letI := x.l; letI := x.o; letI := x.t; letI := x.n; letI := x.d; letI := x.s; letI := x.b; let w := LinearOrderedAddCommGroupWithTop.mk x.p x.k x.j x.u x.h x.f x.g; x.y + @Neg.neg _ w.toNeg x.y = 0
end
section
open CategoryTheory
structure JQSnakeInputAssemblyData where
  C : Type
  [c : Category.{0} C]
  [a : Abelian C]
  L : ShortComplex C
  M : ShortComplex C
  N : ShortComplex C
  P : ShortComplex C
  f : L ⟶ M
  g : M ⟶ N
  h : N ⟶ P
  z : f ≫ g = 0
  t : g ≫ h = 0
  k : Limits.IsLimit (Limits.KernelFork.ofι f z)
  q : Limits.IsColimit (Limits.CokernelCofork.ofπ h t)
  u : M.Exact
  v : Epi M.g
  r : N.Exact
  s : Mono N.f
/-- Snake lemma row diagram. -/
noncomputable abbrev JQSnakeInputAssemblyInput : Type 1 :=
  JQSnakeInputAssemblyData
noncomputable abbrev JQSnakeInputAssemblyLaw0 (x : JQSnakeInputAssemblyInput) : Prop := letI := x.c; letI := x.a; let w := CategoryTheory.ShortComplex.SnakeInput.mk x.L x.M x.N x.P x.f x.g x.h x.z x.t x.k x.q x.u x.v x.r x.s; w.v₀₁ ≫ w.v₁₂ = 0 ∧ w.v₁₂ ≫ w.v₂₃ = 0
end
section
open CategoryTheory
structure JQSnakeTransformationAssemblyData where
  C : Type
  [c : Category.{0} C]
  [a : Abelian C]
  S : ShortComplex.SnakeInput C
  T : ShortComplex.SnakeInput C
  f : S.L₀ ⟶ T.L₀
  g : S.L₁ ⟶ T.L₁
  h : S.L₂ ⟶ T.L₂
  k : S.L₃ ⟶ T.L₃
  p : f ≫ T.v₀₁ = S.v₀₁ ≫ g
  q : g ≫ T.v₁₂ = S.v₁₂ ≫ h
  r : h ≫ T.v₂₃ = S.v₂₃ ≫ k
/-- Snake lemma transformation diagram. -/
noncomputable abbrev JQSnakeTransformationAssemblyInput : Type 1 :=
  JQSnakeTransformationAssemblyData
noncomputable abbrev JQSnakeTransformationAssemblyLaw0 (x : JQSnakeTransformationAssemblyInput) : Prop := letI := x.c; letI := x.a; let w := CategoryTheory.ShortComplex.SnakeInput.Hom.mk (S₁ := x.S) (S₂ := x.T) x.f x.g x.h x.k x.p x.q x.r; w.f₁ ≫ x.T.v₁₂ = x.S.v₁₂ ≫ w.f₂
end
section
open CategoryTheory
structure JQCochainLinkAssemblyData where
  C : Type
  [c : Category.{0} C]
  [a : Limits.HasZeroMorphisms C]
  K : ChainComplex C ℕ
  L : CochainComplex C ℕ
  f : K.X 0 ⟶ L.X 0
  h : K.d 1 0 ≫ f = 0
  k : f ≫ L.d 0 1 = 0
/-- Chain to cochain connection diagram. -/
noncomputable abbrev JQCochainLinkAssemblyInput : Type 1 :=
  JQCochainLinkAssemblyData
noncomputable abbrev JQCochainLinkAssemblyLaw0 (x : JQCochainLinkAssemblyInput) : Prop := letI := x.c; letI := x.a; let w := CochainComplex.ConnectData.mk (K := x.K) (L := x.L) x.f x.h x.k; x.K.d 1 0 ≫ w.d₀ = 0 ∧ w.d₀ ≫ x.L.d 0 1 = 0
end
section
open CategoryTheory
structure JQDegreeShiftAssemblyData : Type 1 where
  p : ℤ
  q : ℤ
  n : ℤ
  h : p + n = q
/-- Cochain degree shift diagram. -/
noncomputable abbrev JQDegreeShiftAssemblyInput : Type 1 :=
  JQDegreeShiftAssemblyData
noncomputable abbrev JQDegreeShiftAssemblyLaw0 (x : JQDegreeShiftAssemblyInput) : Prop := let w := CochainComplex.HomComplex.Triplet.mk (n := x.n) x.p x.q x.h; w.q - w.p = x.n
end
section
open CategoryTheory
structure JQSpectralObjectMapAssemblyData where
  C : Type
  [c : Category.{0} C]
  [a : Abelian C]
  I : Type
  [i : Category.{0} I]
  S : Abelian.SpectralObject C I
  T : Abelian.SpectralObject C I
  u : ∀ n, S.H n ⟶ T.H n
  h : ∀ n m (e : n + 1 = m) {X Y Z : I} (f : X ⟶ Y) (g : Y ⟶ Z), S.δ f g n m e ≫ (u m).app (ComposableArrows.mk₁ f) = (u n).app (ComposableArrows.mk₁ g) ≫ T.δ f g n m e
  X : I
  Y : I
  Z : I
  f : X ⟶ Y
  g : Y ⟶ Z
  n : ℤ
/-- Spectral object transformation diagram. -/
noncomputable abbrev JQSpectralObjectMapAssemblyInput : Type 1 :=
  JQSpectralObjectMapAssemblyData
noncomputable abbrev JQSpectralObjectMapAssemblyLaw0 (x : JQSpectralObjectMapAssemblyInput) : Prop := letI := x.c; letI := x.a; letI := x.i; let w := CategoryTheory.Abelian.SpectralObject.Hom.mk (X := x.S) (X' := x.T) x.u x.h; x.S.δ x.f x.g x.n (x.n+1) rfl ≫ (w.hom (x.n+1)).app (ComposableArrows.mk₁ x.f) = (w.hom x.n).app (ComposableArrows.mk₁ x.g) ≫ x.T.δ x.f x.g x.n (x.n+1) rfl
end
section
open CategoryTheory
structure JQSpectralAssemblyData where
  C : Type
  [c : Category.{0} C]
  [a : Abelian C]
  I : Type
  d : ℤ → ComplexShape I
  b : ℤ
  p : ∀ r, b ≤ r → HomologicalComplex C (d r)
  e : ∀ r s i (k : r + 1 = s) (h : b ≤ r), (p r h).homology i ≅ (p s (by omega)).X i
  r : ℤ
  h : b ≤ r
  i : I
/-- Successive spectral page diagram. -/
noncomputable abbrev JQSpectralAssemblyInput : Type 1 :=
  JQSpectralAssemblyData
noncomputable abbrev JQSpectralAssemblyLaw0 (x : JQSpectralAssemblyInput) : Prop := letI := x.c; letI := x.a; let w := CategoryTheory.SpectralSequence.mk (c := x.d) (r₀ := x.b) x.p x.e; let e := w.iso x.r (x.r+1) x.i rfl x.h; e.hom ≫ e.inv = 𝟙 _
end
section
open CategoryTheory
structure JQSpectralMapAssemblyData where
  C : Type
  [c : Category.{0} C]
  [a : Abelian C]
  I : Type
  d : ℤ → ComplexShape I
  b : ℤ
  S : SpectralSequence C d b
  T : SpectralSequence C d b
  f : ∀ r (h : b ≤ r), S.page r h ⟶ T.page r h
  k : ∀ r s i (t : r + 1 = s) (h : b ≤ r), HomologicalComplex.homologyMap (f r h) i ≫ (T.iso r s i t h).hom = (S.iso r s i t h).hom ≫ (f s (by omega)).f i
  r : ℤ
  i : I
  h : b ≤ r
/-- Spectral page transformation diagram. -/
noncomputable abbrev JQSpectralMapAssemblyInput : Type 1 :=
  JQSpectralMapAssemblyData
noncomputable abbrev JQSpectralMapAssemblyLaw0 (x : JQSpectralMapAssemblyInput) : Prop := letI := x.c; letI := x.a; let w := CategoryTheory.SpectralSequence.Hom.mk (E := x.S) (E' := x.T) x.f x.k; HomologicalComplex.homologyMap (w.hom x.r x.h) x.i ≫ (x.T.iso x.r (x.r+1) x.i rfl x.h).hom = (x.S.iso x.r (x.r+1) x.i rfl x.h).hom ≫ (w.hom (x.r+1) (by have := x.h; omega)).f x.i
end
section
open CategoryTheory
structure JQShortHomotopyAssemblyData where
  C : Type
  [c : Category.{0} C]
  [p : Preadditive C]
  S : ShortComplex C
  T : ShortComplex C
  f : S ⟶ T
  g : S ⟶ T
  a : S.X₁ ⟶ T.X₁
  b : S.X₂ ⟶ T.X₁
  d : S.X₃ ⟶ T.X₂
  e : S.X₃ ⟶ T.X₃
  u : a ≫ T.f = 0
  v : S.g ≫ e = 0
  h : f.τ₁ = S.f ≫ b + a + g.τ₁
  k : f.τ₂ = S.g ≫ d + b ≫ T.f + g.τ₂
  l : f.τ₃ = e + d ≫ T.g + g.τ₃
/-- Short complex homotopy component diagram. -/
noncomputable abbrev JQShortHomotopyAssemblyInput : Type 1 :=
  JQShortHomotopyAssemblyData
noncomputable abbrev JQShortHomotopyAssemblyLaw0 (x : JQShortHomotopyAssemblyInput) : Prop := letI := x.c; letI := x.p; let w := CategoryTheory.ShortComplex.Homotopy.mk (φ₁ := x.f) (φ₂ := x.g) x.a x.u x.b x.d x.e x.v x.h x.k x.l; x.f.τ₂ = x.S.g ≫ w.h₂ + w.h₁ ≫ x.T.f + x.g.τ₂
end
section
open CategoryTheory
structure JQTotalSignsAssemblyData where
  I : Type
  J : Type
  K : Type
  A : ComplexShape I
  B : ComplexShape J
  C : ComplexShape K
  p : I × J → K
  f : I × J → ℤˣ
  g : I × J → ℤˣ
  h : ∀ {i k}, A.Rel i k → ∀ j, C.Rel (p (i,j)) (p (k,j))
  t : ∀ i {j l}, B.Rel j l → C.Rel (p (i,j)) (p (i,l))
  z : ∀ {i k j l}, A.Rel i k → B.Rel j l → g (i,j) * f (i,l) = -f (i,j) * g (k,j)
  i : I
  j : J
  k : I
  l : J
  u : A.Rel i k
  v : B.Rel j l
/-- Total complex sign diagram. -/
noncomputable abbrev JQTotalSignsAssemblyInput : Type 1 :=
  JQTotalSignsAssemblyData
noncomputable abbrev JQTotalSignsAssemblyLaw0 (x : JQTotalSignsAssemblyInput) : Prop := let w := TotalComplexShape.mk (c₁ := x.A) (c₂ := x.B) (c₁₂ := x.C) x.p x.f x.g x.h x.t x.z; w.ε₂ (x.i,x.j) * w.ε₁ (x.i,x.l) = -w.ε₁ (x.i,x.j) * w.ε₂ (x.k,x.j)
end
section
open CategoryTheory
structure JQTotalSwapAssemblyData where
  I : Type
  J : Type
  K : Type
  A : ComplexShape I
  B : ComplexShape J
  C : ComplexShape K
  [a : TotalComplexShape A B C]
  [b : TotalComplexShape B A C]
  h : ∀ i j, b.π (j,i) = a.π (i,j)
  s : I → J → ℤˣ
  u : ∀ {i k}, A.Rel i k → ∀ j, s i j * a.ε₁ (i,j) = b.ε₂ (j,i) * s k j
  v : ∀ i {j l}, B.Rel j l → s i j * a.ε₂ (i,j) = b.ε₁ (j,i) * s i l
  i : I
  k : I
  j : J
  t : A.Rel i k
/-- Total complex interchange diagram. -/
noncomputable abbrev JQTotalSwapAssemblyInput : Type 1 :=
  JQTotalSwapAssemblyData
noncomputable abbrev JQTotalSwapAssemblyLaw0 (x : JQTotalSwapAssemblyInput) : Prop := letI := x.a; letI := x.b; let w := TotalComplexShapeSymmetry.mk (c₁ := x.A) (c₂ := x.B) (c₁₂ := x.C) x.h x.s x.u x.v; w.σ x.i x.j * x.a.ε₁ (x.i,x.j) = x.b.ε₂ (x.j,x.i) * w.σ x.k x.j
end
section
open CategoryTheory
structure JQSheafGenerationAssemblyData where
  C : Type
  [c : Category.{0} C]
  J : GrothendieckTopology C
  R : Sheaf J RingCat.{0}
  M : SheafOfModules.{0} R
  I : Type
  [a : HasWeakSheafify J AddCommGrpCat.{0}]
  [b : J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  s : I → M.sections
  h : Epi (M.freeHomEquiv.symm s)
/-- Sheaf generating family diagram. -/
noncomputable abbrev JQSheafGenerationAssemblyInput : Type 1 :=
  JQSheafGenerationAssemblyData
noncomputable abbrev JQSheafGenerationAssemblyLaw0 (x : JQSheafGenerationAssemblyInput) : Prop := letI := x.c; letI := x.a; letI := x.b; let w := SheafOfModules.GeneratingSections.mk (M := x.M) x.I x.s x.h; Epi (x.M.freeHomEquiv.symm w.s)
end
section
open CategoryTheory
structure JQModuleLocalAssemblyData where
  C : Type
  [c : Category.{0} C]
  J : GrothendieckTopology C
  R : Sheaf J RingCat.{0}
  M : SheafOfModules.{0} R
  I : Type
  [a : ∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{0}]
  [b : ∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{0}]
  X : I → C
  h : J.CoversTop X
  s : ∀ i, (M.over (X i)).GeneratingSections
  i : I
/-- Local sheaf generation diagram. -/
noncomputable abbrev JQModuleLocalAssemblyInput : Type 1 :=
  JQModuleLocalAssemblyData
noncomputable abbrev JQModuleLocalAssemblyLaw0 (x : JQModuleLocalAssemblyInput) : Prop := letI := x.c; letI := x.a; letI := x.b; let w := SheafOfModules.LocalGeneratorsData.mk (M := x.M) x.I x.X x.h x.s; Epi ((x.M.over (x.X x.i)).freeHomEquiv.symm (w.generators x.i).s)
end
section
open CategoryTheory
structure JQModuleQuasicoherenceAssemblyData where
  C : Type
  [c : Category.{0} C]
  J : GrothendieckTopology C
  R : Sheaf J RingCat.{0}
  M : SheafOfModules.{0} R
  I : Type
  [a : ∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{0}]
  [b : ∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{0}]
  X : I → C
  h : J.CoversTop X
  s : ∀ i, (M.over (X i)).Presentation
/-- Local sheaf presentation diagram. -/
noncomputable abbrev JQModuleQuasicoherenceAssemblyInput : Type 1 :=
  JQModuleQuasicoherenceAssemblyData
noncomputable abbrev JQModuleQuasicoherenceAssemblyLaw0 (x : JQModuleQuasicoherenceAssemblyInput) : Prop := letI := x.c; letI := x.a; letI := x.b; let w := SheafOfModules.QuasicoherentData.mk (M := x.M) x.I x.X x.h x.s; x.J.CoversTop w.X
end
section
open CategoryTheory
structure JQPresheafDerivAssemblyData where
  C : Type
  [c : Category.{0} C]
  S : Cᵒᵖ ⥤ CommRingCat.{0}
  R : Cᵒᵖ ⥤ CommRingCat.{0}
  F : C ⥤ C
  M : PresheafOfModulesOfCommRing.{0} R
  p : S ⟶ F.op ⋙ R
  d : ∀ {X}, R.obj X →+ M.obj X
  h : ∀ {X} (a b : R.obj X), d (a*b) = a • d b + b • d a
  k : ∀ {X Y} (f : X ⟶ Y) (a : R.obj X), d (R.map f a) = M.map f (d a)
  u : ∀ {X} (a : S.obj X), d (p.app X a) = 0
  X : Cᵒᵖ
  a : R.obj X
  b : R.obj X
/-- Relative presheaf derivation diagram. -/
noncomputable abbrev JQPresheafDerivAssemblyInput : Type 1 :=
  JQPresheafDerivAssemblyData
noncomputable abbrev JQPresheafDerivAssemblyLaw0 (x : JQPresheafDerivAssemblyInput) : Prop := letI := x.c; let w := PresheafOfModulesOfCommRing.Derivation.mk (M := x.M) (φ := x.p) x.d x.h x.k x.u; w.d (x.a*x.b) = x.a • w.d x.b + x.b • w.d x.a
end
section
open CategoryTheory
structure JQPresheafUniversalAssemblyData where
  C : Type
  [c : Category.{0} C]
  S : Cᵒᵖ ⥤ CommRingCat.{0}
  R : Cᵒᵖ ⥤ CommRingCat.{0}
  F : C ⥤ C
  M : PresheafOfModulesOfCommRing.{0} R
  p : S ⟶ F.op ⋙ R
  d : M.Derivation p
  f : ∀ {N : PresheafOfModulesOfCommRing.{0} R}, N.Derivation p → (M ⟶ N)
  h : ∀ {N : PresheafOfModulesOfCommRing.{0} R} (e : N.Derivation p), d.postcomp (f e) = e
  k : ∀ {N : PresheafOfModulesOfCommRing.{0} R} (u v : M ⟶ N), d.postcomp u = d.postcomp v → u = v
  N : PresheafOfModulesOfCommRing.{0} R
  e : N.Derivation p
/-- Universal presheaf derivation diagram. -/
noncomputable abbrev JQPresheafUniversalAssemblyInput : Type 1 :=
  JQPresheafUniversalAssemblyData
noncomputable abbrev JQPresheafUniversalAssemblyLaw0 (x : JQPresheafUniversalAssemblyInput) : Prop := letI := x.c; let w := PresheafOfModulesOfCommRing.Derivation.Universal.mk (d := x.d) x.f x.h x.k; x.d.postcomp (w.desc x.e) = x.e
end
section
open CategoryTheory
structure JQCokernelLiftAssemblyData where
  A : Type
  [a : Ring A]
  M : Type
  N : Type
  [m : AddCommGroup M]
  [n : AddCommGroup N]
  [r : Module A M]
  [s : Module A N]
  P : Module.Presentation.{0,0} A N
  f : M →ₗ[A] N
  I : Type
  g : I → M
  l : I → P.G →₀ A
  h : ∀ i, P.π (l i) = f (g i)
  i : I
/-- Module presentation lift diagram. -/
noncomputable abbrev JQCokernelLiftAssemblyInput : Type 1 :=
  JQCokernelLiftAssemblyData
noncomputable abbrev JQCokernelLiftAssemblyLaw0 (x : JQCokernelLiftAssemblyInput) : Prop := letI := x.a; letI := x.m; letI := x.n; letI := x.r; letI := x.s; let w := Module.Presentation.CokernelData.mk (pres₂ := x.P) (f := x.f) (g₁ := x.g) x.l x.h; x.P.π (w.lift x.i) = x.f (x.g x.i)
end
section
open CategoryTheory
structure JQPresentationUniversalAssemblyData where
  A : Type
  [a : Ring A]
  M : Type
  [m : AddCommGroup M]
  [r : Module A M]
  P : Module.Relations.{0,0,0} A
  u : P.Solution M
  d : ∀ {N : Type} [AddCommGroup N] [Module A N], P.Solution N → M →ₗ[A] N
  h : ∀ {N : Type} [AddCommGroup N] [Module A N] (s : P.Solution N), u.postcomp (d s) = s
  k : ∀ {N : Type} [AddCommGroup N] [Module A N] {f g : M →ₗ[A] N}, u.postcomp f = u.postcomp g → f = g
  N : Type
  [n : AddCommGroup N]
  [b : Module A N]
  s : P.Solution N
/-- Module solution factorization diagram. -/
noncomputable abbrev JQPresentationUniversalAssemblyInput : Type 1 :=
  JQPresentationUniversalAssemblyData
noncomputable abbrev JQPresentationUniversalAssemblyLaw0 (x : JQPresentationUniversalAssemblyInput) : Prop := letI := x.a; letI := x.m; letI := x.r; letI := x.n; letI := x.b; let w := Module.Relations.Solution.IsPresentationCore.mk (solution := x.u) x.d x.h x.k; x.u.postcomp (w.desc x.s) = x.s
end
section
open CategoryTheory
structure JQPolynomialLawAssemblyData where
  R : Type
  [r : CommSemiring R]
  M : Type
  N : Type
  [m : AddCommMonoid M]
  [n : AddCommMonoid N]
  [a : Module R M]
  [b : Module R N]
  f : ∀ S : Type, [CommSemiring S] → [Algebra R S] → TensorProduct R S M → TensorProduct R S N
  h : ∀ {S : Type} [CommSemiring S] [Algebra R S] {T : Type} [CommSemiring T] [Algebra R T] (p : S →ₐ[R] T), p.toLinearMap.rTensor N ∘ f S = f T ∘ p.toLinearMap.rTensor M
  S : Type
  T : Type
  [s : CommSemiring S]
  [t : CommSemiring T]
  [u : Algebra R S]
  [v : Algebra R T]
  p : S →ₐ[R] T
  y : TensorProduct R S M
/-- Polynomial law base change diagram. -/
noncomputable abbrev JQPolynomialLawAssemblyInput : Type 1 :=
  JQPolynomialLawAssemblyData
noncomputable abbrev JQPolynomialLawAssemblyLaw0 (x : JQPolynomialLawAssemblyInput) : Prop := letI := x.r; letI := x.m; letI := x.n; letI := x.a; letI := x.b; letI := x.s; letI := x.t; letI := x.u; letI := x.v; let w := PolynomialLaw.mk (R := x.R) (M := x.M) (N := x.N) x.f x.h; x.p.toLinearMap.rTensor x.N (w.toFun' x.S x.y) = w.toFun' x.T (x.p.toLinearMap.rTensor x.M x.y)
end
section
open CategoryTheory
structure JQFractionalPairAssemblyData where
  K : Type
  [k : Field K]
  [l : LinearOrder K]
  [u : IsStrictOrderedRing K]
  b : ℤ
  y : K
  f : K
  h : y = b + f
  s : 0 ≤ f
  t : f < 1
/-- Continued fraction remainder diagram. -/
noncomputable abbrev JQFractionalPairAssemblyInput : Type 1 :=
  JQFractionalPairAssemblyData
noncomputable abbrev JQFractionalPairAssemblyLaw0 (x : JQFractionalPairAssemblyInput) : Prop := letI := x.k; letI := x.l; letI := x.u; let w := GenContFract.IntFractPair.mk x.b x.f; (w.b : x.K) + w.fr = x.y
end
section
open CategoryTheory
structure JQHahnSeedAssemblyData where
  K : Type
  [k : DivisionRing K]
  [t : LinearOrder K]
  [r : IsOrderedRing K]
  [a : Archimedean K]
  M : Type
  [m : AddCommGroup M]
  [l : LinearOrder M]
  [o : IsOrderedAddMonoid M]
  [u : Module K M]
  [s : IsOrderedModule K M]
  R : Type
  [b : AddCommGroup R]
  [x : LinearOrder R]
  [p : Module K R]
  S : FiniteArchimedeanClass M → Submodule K M
  h : ∀ i, Disjoint (FiniteArchimedeanClass.ball K i) (S i)
  q : ∀ i, FiniteArchimedeanClass.ball K i ⊔ S i = FiniteArchimedeanClass.closedBall K i
  f : ∀ i, (S i) →ₗ[K] R
  z : ∀ i, StrictMono (f i)
  i : FiniteArchimedeanClass M
  y : S i
  v : S i
  d : y < v
/-- Hahn coefficient selection diagram. -/
noncomputable abbrev JQHahnSeedAssemblyInput : Type 1 :=
  JQHahnSeedAssemblyData
noncomputable abbrev JQHahnSeedAssemblyLaw0 (x : JQHahnSeedAssemblyInput) : Prop := letI := x.k; letI := x.t; letI := x.r; letI := x.a; letI := x.m; letI := x.l; letI := x.o; letI := x.u; letI := x.s; letI := x.b; letI := x.x; letI := x.p; let w := HahnEmbedding.Seed.mk (HahnEmbedding.ArchimedeanStrata.mk x.S x.h x.q) x.f x.z; w.coeff x.i x.y < w.coeff x.i x.v
end
section
open CategoryTheory
structure JQGradedLieAssemblyData where
  R : Type
  [r : CommRing R]
  L : Type
  [l : LieRing L]
  [a : LieAlgebra R L]
  F : ℕ → Submodule R L
  [b : SetLike.GradedBracket F F]
  [d : DirectSum.Decomposition F]
  y : L
/-- Lie grading reconstruction diagram. -/
noncomputable abbrev JQGradedLieAssemblyInput : Type 1 :=
  JQGradedLieAssemblyData
noncomputable abbrev JQGradedLieAssemblyLaw0 (x : JQGradedLieAssemblyInput) : Prop := letI := x.r; letI := x.l; letI := x.a; letI := x.b; letI := x.d; let w := GradedLieAlgebra.mk (ℒ := x.F); DirectSum.coeAddMonoidHom x.F (w.toDecomposition.decompose' x.y) = x.y
end
section
open CategoryTheory
structure JQOrderedInverseAssemblyData where
  A : Type
  [m : CommMonoidWithZero A]
  [l : LinearOrder A]
  [p : PosMulStrictMono A]
  [b : OrderBot A]
  [s : IsBotZeroClass A]
  [i : Inv A]
  [d : Div A]
  [z : ZPow A]
  [t : Nontrivial A]
  q : ∀ a b : A, a / b = a * b⁻¹
  e : ∀ a : A, a ^ (0 : ℤ) = 1
  u : ∀ n : ℕ, ∀ a : A, a ^ (n.succ : ℤ) = a ^ (n : ℤ) * a
  k : ∀ n : ℕ, ∀ a : A, a ^ (Int.negSucc n) = (a ^ (n.succ : ℤ))⁻¹
  f : (0 : A)⁻¹ = 0
  h : ∀ a : A, a ≠ 0 → a * a⁻¹ = 1
  y : A
  w : 0 < y
/-- Ordered inversion diagram. -/
noncomputable abbrev JQOrderedInverseAssemblyInput : Type 1 :=
  JQOrderedInverseAssemblyData
noncomputable abbrev JQOrderedInverseAssemblyLaw0 (x : JQOrderedInverseAssemblyInput) : Prop := letI := x.m; letI := x.l; letI := x.p; letI := x.b; letI := x.s; letI := x.i; letI := x.d; letI := x.z; letI := x.t; letI : LinearOrderedCommMonoidWithZero x.A := LinearOrderedCommMonoidWithZero.mk; let v := LinearOrderedCommGroupWithZero.mk x.q x.e x.u x.k x.f x.h; x.y * @Inv.inv _ v.toInv x.y = 1
end
section
open CategoryTheory
structure JQAdditivePartsAssemblyData where
  A : Type
  [m : AddGroup A]
  [o : Lattice A]
  f : A → A
  g : A → A
  h : ∀ a, f a = a ⊔ 0
  k : ∀ a, g a = -a ⊔ 0
  y : A
/-- Additive lattice parts diagram. -/
noncomputable abbrev JQAdditivePartsAssemblyInput : Type 1 :=
  JQAdditivePartsAssemblyData
noncomputable abbrev JQAdditivePartsAssemblyLaw0 (x : JQAdditivePartsAssemblyInput) : Prop := letI := x.m; letI := x.o; let p := PosPart.mk x.f; let q := NegPart.mk x.g; 0 ≤ p.posPart x.y ∧ 0 ≤ q.negPart x.y
end
section
open CategoryTheory
structure JQMultiplicativePartsAssemblyData where
  A : Type
  [m : Group A]
  [o : Lattice A]
  f : A → A
  g : A → A
  h : ∀ a, f a = a ⊔ 1
  k : ∀ a, g a = a⁻¹ ⊔ 1
  y : A
/-- Multiplicative lattice parts diagram. -/
noncomputable abbrev JQMultiplicativePartsAssemblyInput : Type 1 :=
  JQMultiplicativePartsAssemblyData
noncomputable abbrev JQMultiplicativePartsAssemblyLaw0 (x : JQMultiplicativePartsAssemblyInput) : Prop := letI := x.m; letI := x.o; let p := OneLePart.mk x.f; let q := LeOnePart.mk x.g; 1 ≤ p.oneLePart x.y ∧ 1 ≤ q.leOnePart x.y
end
section
open CategoryTheory
structure JQFormalGroupAssemblyData where
  R : Type
  [r : CommRing R]
  f : MvPowerSeries (Fin 2) R
  h : f.constantCoeff = 0
  k : f.coeff (Finsupp.single 0 1) = 1
  t : f.coeff (Finsupp.single 1 1) = 1
  u : f.subst ![f.subst ![MvPowerSeries.X (0 : Fin 3), MvPowerSeries.X 1], MvPowerSeries.X 2] = f.subst ![MvPowerSeries.X (0 : Fin 3), f.subst ![MvPowerSeries.X 1, MvPowerSeries.X 2]] (S := R)
/-- Formal group power series diagram. -/
noncomputable abbrev JQFormalGroupAssemblyInput : Type 1 :=
  JQFormalGroupAssemblyData
noncomputable abbrev JQFormalGroupAssemblyLaw0 (x : JQFormalGroupAssemblyInput) : Prop := letI := x.r; let w := FormalGroup.mk x.f x.h x.k x.t x.u; w.toPowerSeries.coeff (Finsupp.single 0 1) = 1 ∧ w.toPowerSeries.coeff (Finsupp.single 1 1) = 1
end
section
open CategoryTheory
structure JQBialgebraCounitAssemblyData where
  R : Type
  [r : CommSemiring R]
  A : Type
  [s : Semiring A]
  [a : Algebra R A]
  [c : Coalgebra R A]
  h : CoalgebraStruct.counit (R := R) (1 : A) = 1
  k : (LinearMap.mul R A).compr₂ CoalgebraStruct.counit = (LinearMap.mul R R).compl₁₂ CoalgebraStruct.counit CoalgebraStruct.counit
  t : CoalgebraStruct.comul (R := R) (1 : A) = 1
  u : (LinearMap.mul R A).compr₂ CoalgebraStruct.comul = (LinearMap.mul R (TensorProduct R A A)).compl₁₂ CoalgebraStruct.comul CoalgebraStruct.comul
  y : A
  z : A
/-- Bialgebra compatibility diagram. -/
noncomputable abbrev JQBialgebraCounitAssemblyInput : Type 1 :=
  JQBialgebraCounitAssemblyData
noncomputable abbrev JQBialgebraCounitAssemblyLaw0 (x : JQBialgebraCounitAssemblyInput) : Prop := letI := x.r; letI := x.s; letI := x.a; letI := x.c; let w := Bialgebra.mk (R := x.R) (A := x.A) x.h x.k x.t x.u; w.toCoalgebra.toCoalgebraStruct.counit (x.y*x.z) = CoalgebraStruct.counit (R := x.R) x.y * CoalgebraStruct.counit (R := x.R) x.z
end
section
open CategoryTheory
structure JQFreeGroupoidAssemblyData where
  G : Type
  [g : Groupoid.{0} G]
  [q : Quiver.{0} (IsFreeGroupoid.Generators G)]
  f : ∀ {a b : IsFreeGroupoid.Generators G}, (a ⟶ b) → ((show G from a) ⟶ b)
  h : ∀ {X : Type} [Group X] (t : Quiver.Labelling (IsFreeGroupoid.Generators G) X), ∃! F : G ⥤ CategoryTheory.SingleObj X, ∀ (a b) (e : a ⟶ b), F.map (f e) = t e
  X : Type
  [x : Group X]
  t : Quiver.Labelling (IsFreeGroupoid.Generators G) X
/-- Free groupoid generator diagram. -/
noncomputable abbrev JQFreeGroupoidAssemblyInput : Type 1 :=
  JQFreeGroupoidAssemblyData
noncomputable abbrev JQFreeGroupoidAssemblyLaw0 (x : JQFreeGroupoidAssemblyInput) : Prop := letI := x.g; letI := x.q; letI := x.x; let w := IsFreeGroupoid.mk (G := x.G) x.q x.f x.h; ∃! F : x.G ⥤ CategoryTheory.SingleObj x.X, ∀ (a b) (e : a ⟶ b), F.map (w.of e) = x.t e
end
section
open CategoryTheory
structure JQChevalleyAssemblyData where
  I : Type
  [i : Finite I]
  R : Type
  [r : CommRing R]
  L : Type
  [l : LieRing L]
  [a : LieAlgebra R L]
  H : LieSubalgebra R L
  A : Matrix I I ℤ
  h : I → L
  e : I → L
  f : I → L
  t : H = LieSubalgebra.lieSpan R L (Set.range h)
  s : LieSubalgebra.lieSpan R L (Set.range e ∪ Set.range f) = ⊤
  u : LinearIndependent R h
  v : A.Nondegenerate
  k : ∀ j, IsSl2Triple (h j) (e j) (f j)
  b : ∀ j m, ⁅h j,h m⁆ = 0
  c : ∀ j m, ⁅h m,e j⁆ = A j m • e j
  d : ∀ j m, ⁅h m,f j⁆ = -A j m • f j
  g : ∀ j m, j ≠ m → ⁅e j,f m⁆ = 0
  j : I
  m : I
/-- Lie basis generator diagram. -/
noncomputable abbrev JQChevalleyAssemblyInput : Type 1 :=
  JQChevalleyAssemblyData
noncomputable abbrev JQChevalleyAssemblyLaw0 (x : JQChevalleyAssemblyInput) : Prop := letI := x.i; letI := x.r; letI := x.l; letI := x.a; let w := LieAlgebra.Basis.mk (H := x.H) x.A x.h x.e x.f x.t x.s x.u x.v x.k x.b x.c x.d x.g; ⁅w.h x.m,w.e x.j⁆ = w.A x.j x.m • w.e x.j
end
section
open CategoryTheory
structure JQGradedProductAssemblyData where
  A : ℕ → Type
  [m : ∀ i, AddCommMonoid (A i)]
  f : ∀ {i j}, A i → A j → A (i+j)
  h : ∀ {i j} (a : A i), f a (0 : A j) = 0
  k : ∀ {i j} (b : A j), f (0 : A i) b = 0
  l : ∀ {i j} (a : A i) (b c : A j), f a (b+c) = f a b + f a c
  r : ∀ {i j} (a b : A i) (c : A j), f (a+b) c = f a c + f b c
  i : ℕ
  j : ℕ
  a : A i
  b : A j
  c : A j
/-- Graded bilinear product diagram. -/
noncomputable abbrev JQGradedProductAssemblyInput : Type 1 :=
  JQGradedProductAssemblyData
noncomputable abbrev JQGradedProductAssemblyLaw0 (x : JQGradedProductAssemblyInput) : Prop := letI := x.m; letI : GradedMonoid.GMul x.A := GradedMonoid.GMul.mk x.f; let w := DirectSum.GNonUnitalNonAssocSemiring.mk (A := x.A) x.h x.k x.l x.r; w.toGMul.mul x.a (x.b+x.c) = x.f x.a x.b + x.f x.a x.c
end
/-- a chosen root shape of a polynomial tree -/
abbrev JBCofixRootLabel : Type _ := Σ F : PFunctor.{0,0}, F.A
noncomputable abbrev JBCofixRootLabelProperty (x : JBCofixRootLabel) : Prop := by
  rcases x with ⟨F,a⟩
  exact PFunctor.Approx.head' (@PFunctor.Approx.CofixA.intro F 0 a (fun _ => PFunctor.Approx.CofixA.continue)) = a
/-- a sequence of finite tree approximations agreeing at consecutive depths -/
abbrev JBCompatibleTreeLevels : Type _ := Σ F : PFunctor.{0,0}, {x : ∀ n, PFunctor.Approx.CofixA F n // PFunctor.Approx.AllAgree x}
noncomputable abbrev JBCompatibleTreeLevelsProperty (x : JBCompatibleTreeLevels) : Prop := by
  rcases x with ⟨F,x,h⟩
  exact ∀ n, (@PFunctor.MIntl.mk F x h).approx n = x n
/-- a function of two arguments and one point of each input type -/
abbrev JBPairedFunctionValue : Type _ := Σ A : Type, Σ B : Type, Σ C : Type, (A → B → C) × A × B
noncomputable abbrev JBPairedFunctionValueProperty (x : JBPairedFunctionValue) : Prop := by
  rcases x with ⟨A,B,C,f,x,y⟩
  exact let q := @Function.HasUncurry.mk (A → B → C) (A × B) C Function.uncurry; q.uncurry f (x,y) = f x y
/-- an element of a possibly noncommutative ring -/
abbrev JBCommutatorSelfPair : Type _ := Σ A : Type, Σ _s : Ring A, A
noncomputable abbrev JBCommutatorSelfPairProperty (x : JBCommutatorSelfPair) : Prop := by
  rcases x with ⟨A,h,x⟩
  exact letI := h; let q := @Bracket.mk A A (fun a b => a*b - b*a); q.bracket x x = 0
section
open CategoryTheory
structure JQGradedCommutativeAssemblyData where
  A : ℕ → Type
  [m : GradedMonoid.GMul A]
  [o : GradedMonoid.GOne A]
  h : ∀ a : GradedMonoid A, 1 * a = a
  k : ∀ a : GradedMonoid A, a * 1 = a
  t : ∀ a b c : GradedMonoid A, a * b * c = a * (b * c)
  p : ∀ n : ℕ, ∀ {i}, A i → A (n • i)
  z : ∀ a : GradedMonoid A, GradedMonoid.mk (A := A) (0 • a.fst) (p 0 a.snd) = 1
  s : ∀ n : ℕ, ∀ a : GradedMonoid A, GradedMonoid.mk (A := A) (n.succ • a.fst) (p n.succ a.snd) = GradedMonoid.mk (A := A) (n • a.fst) (p n a.snd) * a
  b : ∀ a b : GradedMonoid A, a * b = b * a
  y : GradedMonoid A
  n : ℕ
/-- Graded monoid power diagram. -/
noncomputable abbrev JQGradedCommutativeAssemblyInput : Type 1 :=
  JQGradedCommutativeAssemblyData
noncomputable abbrev JQGradedCommutativeAssemblyLaw0 (x : JQGradedCommutativeAssemblyInput) : Prop := letI := x.m; letI := x.o; letI := GradedMonoid.GMonoid.mk (A := x.A) x.h x.k x.t x.p x.z x.s; let w := GradedMonoid.GCommMonoid.mk x.b; GradedMonoid.mk (A := x.A) (x.n.succ • x.y.fst) (w.toGMonoid.gnpow x.n.succ x.y.snd) = GradedMonoid.mk (A := x.A) (x.n • x.y.fst) (x.p x.n x.y.snd) * x.y
end
section
open CategoryTheory
structure JQGradedNaturalAssemblyData where
  A : ℕ → Type
  [m : ∀ i, AddCommMonoid (A i)]
  [v : DirectSum.GNonUnitalNonAssocSemiring A]
  [o : GradedMonoid.GOne A]
  h : ∀ a : GradedMonoid A, 1 * a = a
  k : ∀ a : GradedMonoid A, a * 1 = a
  t : ∀ a b c : GradedMonoid A, a * b * c = a * (b * c)
  p : ∀ n : ℕ, ∀ {i}, A i → A (n • i)
  z : ∀ a : GradedMonoid A, GradedMonoid.mk (A := A) (0 • a.fst) (p 0 a.snd) = 1
  s : ∀ n : ℕ, ∀ a : GradedMonoid A, GradedMonoid.mk (A := A) (n.succ • a.fst) (p n.succ a.snd) = GradedMonoid.mk (A := A) (n • a.fst) (p n a.snd) * a
  b : ∀ a b : GradedMonoid A, a * b = b * a
  f : ℕ → A 0
  r : f 0 = 0
  u : ∀ n, f (n+1) = f n + o.one
  n : ℕ
/-- Graded natural scalar diagram. -/
noncomputable abbrev JQGradedNaturalAssemblyInput : Type 1 :=
  JQGradedNaturalAssemblyData
noncomputable abbrev JQGradedNaturalAssemblyLaw0 (x : JQGradedNaturalAssemblyInput) : Prop := letI := x.m; letI := x.v; letI := x.o; letI := DirectSum.GSemiring.mk (A := x.A) x.h x.k x.t x.p x.z x.s x.f x.r x.u; let w := DirectSum.GCommSemiring.mk x.b; w.toGSemiring.natCast (x.n+1) = x.f x.n + x.o.one
end
section
open CategoryTheory
structure JQGradedIntegerAssemblyData where
  A : ℕ → Type
  [m : ∀ i, AddCommGroup (A i)]
  [v : DirectSum.GSemiring A]
  f : ℤ → A 0
  h : ∀ n : ℕ, f n = v.natCast n
  k : ∀ n : ℕ, f (Int.negSucc n) = -v.natCast (n+1)
  b : ∀ a b : GradedMonoid A, a * b = b * a
  n : ℕ
/-- Graded integer scalar diagram. -/
noncomputable abbrev JQGradedIntegerAssemblyInput : Type 1 :=
  JQGradedIntegerAssemblyData
noncomputable abbrev JQGradedIntegerAssemblyLaw0 (x : JQGradedIntegerAssemblyInput) : Prop := letI := x.m; letI := x.v; letI := DirectSum.GRing.mk (A := x.A) x.f x.h x.k; let w := DirectSum.GCommRing.mk x.b; w.toGRing.intCast (Int.negSucc x.n) = -x.v.natCast (x.n+1)
end
section
open CategoryTheory
structure JQGradedScalarAssemblyData where
  R : Type
  [r : CommSemiring R]
  A : ℕ → Type
  [m : ∀ i, AddCommMonoid (A i)]
  [s : ∀ i, Module R (A i)]
  [v : DirectSum.GSemiring A]
  f : R →+ A 0
  h : f 1 = v.toGOne.one
  k : ∀ a b, GradedMonoid.mk (A := A) 0 (f (a*b)) = GradedMonoid.mk (A := A) (0+0) (v.toGMul.mul (f a) (f b))
  l : ∀ a (y : GradedMonoid A), GradedMonoid.mk (A := A) 0 (f a) * y = y * GradedMonoid.mk (A := A) 0 (f a)
  t : ∀ a : R, ∀ y : GradedMonoid A, a • y = GradedMonoid.mk (A := A) 0 (f a) * y
  a : R
  y : GradedMonoid A
/-- Graded algebra scalar diagram. -/
noncomputable abbrev JQGradedScalarAssemblyInput : Type 1 :=
  JQGradedScalarAssemblyData
noncomputable abbrev JQGradedScalarAssemblyLaw0 (x : JQGradedScalarAssemblyInput) : Prop := letI := x.r; letI := x.m; letI := x.s; letI := x.v; let w := DirectSum.GAlgebra.mk (A := x.A) x.f x.h x.k x.l x.t; x.a • x.y = GradedMonoid.mk (A := x.A) 0 (w.toFun x.a) * x.y
end
section
open CategoryTheory
structure JQExteriorRelationAssemblyData where
  R : Type
  [r : CommRing R]
  M : Type
  [m : AddCommGroup M]
  [a : Module R M]
  N : Type
  [n : AddCommGroup N]
  [b : Module R N]
  I : Type
  [d : DecidableEq I]
  u : (exteriorPower.presentation.relations R I M).Solution N
  f : I → M
  i : I
  j : I
  h : f i = f j
  k : i ≠ j
  y : M
  z : M
  c : R
/-- Exterior presentation relation diagram. -/
noncomputable abbrev JQExteriorRelationAssemblyInput : Type 1 :=
  JQExteriorRelationAssemblyData
noncomputable abbrev JQExteriorRelationAssemblyLaw0 (x : JQExteriorRelationAssemblyInput) : Prop := letI := x.r; letI := x.m; letI := x.a; letI := x.n; letI := x.b; letI := x.d; let w := exteriorPower.presentation.Rels.add (R := x.R) x.f x.i x.y x.z; Finsupp.linearCombination x.R x.u.var ((exteriorPower.presentation.relations x.R x.I x.M).relation w) = 0
noncomputable abbrev JQExteriorRelationAssemblyLaw1 (x : JQExteriorRelationAssemblyInput) : Prop := letI := x.r; letI := x.m; letI := x.a; letI := x.n; letI := x.b; letI := x.d; let w := exteriorPower.presentation.Rels.smul (R := x.R) x.f x.i x.c x.y; Finsupp.linearCombination x.R x.u.var ((exteriorPower.presentation.relations x.R x.I x.M).relation w) = 0
noncomputable abbrev JQExteriorRelationAssemblyLaw2 (x : JQExteriorRelationAssemblyInput) : Prop := letI := x.r; letI := x.m; letI := x.a; letI := x.n; letI := x.b; letI := x.d; let w := exteriorPower.presentation.Rels.alt (R := x.R) x.f x.i x.j x.h x.k; Finsupp.linearCombination x.R x.u.var ((exteriorPower.presentation.relations x.R x.I x.M).relation w) = 0
end
section
open CategoryTheory
structure JQTautologicalRelationAssemblyData where
  R : Type
  [r : Ring R]
  M : Type
  [m : AddCommGroup M]
  [a : Module R M]
  N : Type
  [n : AddCommGroup N]
  [b : Module R N]
  u : (Module.Presentation.tautologicalRelations R M).Solution N
  y : M
  z : M
  c : R
/-- Tautological module relation diagram. -/
noncomputable abbrev JQTautologicalRelationAssemblyInput : Type 1 :=
  JQTautologicalRelationAssemblyData
noncomputable abbrev JQTautologicalRelationAssemblyLaw0 (x : JQTautologicalRelationAssemblyInput) : Prop := letI := x.r; letI := x.m; letI := x.a; letI := x.n; letI := x.b; let w := Module.Presentation.tautological.R.add (A := x.R) x.y x.z; Finsupp.linearCombination x.R x.u.var ((Module.Presentation.tautologicalRelations x.R x.M).relation w) = 0
noncomputable abbrev JQTautologicalRelationAssemblyLaw1 (x : JQTautologicalRelationAssemblyInput) : Prop := letI := x.r; letI := x.m; letI := x.a; letI := x.n; letI := x.b; let w := Module.Presentation.tautological.R.smul (A := x.R) x.c x.y; Finsupp.linearCombination x.R x.u.var ((Module.Presentation.tautologicalRelations x.R x.M).relation w) = 0
end
section
open CategoryTheory
structure JQSheafScalarAssemblyData where
  C : Type
  [c : Category.{0} C]
  J : GrothendieckTopology C
  R : Sheaf J RingCat.{0}
  S : Cᵒᵖ ⥤ RingCat.{0}
  a : S ⟶ R.obj
  M : PresheafOfModules.{0} S
  A : Sheaf J AddCommGrpCat.{0}
  p : M.presheaf ⟶ A.obj
  X : Cᵒᵖ
  Y : Cᵒᵖ
  r : R.obj.obj X
  m : A.obj.obj X
  v : A.obj.obj X
  h : ∀ ⦃U⦄ (f : X ⟶ U) (s : S.obj U), a.app U s = R.obj.map f r → ∀ u : M.obj U, p.app U u = A.obj.map f m → A.obj.map f v = p.app U (s • u)
  f : X ⟶ Y
  s : S.obj Y
  k : a.app Y s = R.obj.map f r
  u : M.obj Y
  t : p.app Y u = A.obj.map f m
/-- Local scalar lifting diagram. -/
noncomputable abbrev JQSheafScalarAssemblyInput : Type 1 :=
  JQSheafScalarAssemblyData
noncomputable abbrev JQSheafScalarAssemblyLaw0 (x : JQSheafScalarAssemblyInput) : Prop := letI := x.c; let w := PresheafOfModules.Sheafify.SMulCandidate.mk (α := x.a) (φ := x.p) (r := x.r) (m := x.m) x.v x.h; x.A.obj.map x.f w.x = x.p.app x.Y (x.s • x.u)
end
section
open CategoryTheory
structure JQGradedUnitAssemblyData where
  A : ℕ → Type
  [m : GradedMonoid.GMul A]
  e : A 0
  h : ∀ a : GradedMonoid A, GradedMonoid.mk (A := A) 0 e * a = a
  y : GradedMonoid A
/-- Homogeneous identity diagram. -/
noncomputable abbrev JQGradedUnitAssemblyInput : Type 1 :=
  JQGradedUnitAssemblyData
noncomputable abbrev JQGradedUnitAssemblyLaw0 (x : JQGradedUnitAssemblyInput) : Prop := letI := x.m; let w := GradedMonoid.GOne.mk (A := x.A) x.e; GradedMonoid.mk (A := x.A) 0 w.one * x.y = x.y
end
section
open CategoryTheory
structure JQGradedModuleAssemblyData where
  A : ℕ → Type
  M : ℕ → Type
  [a : ∀ i, AddMonoid (A i)]
  [m : ∀ j, AddMonoid (M j)]
  [g : GradedMonoid.GMonoid A]
  [s : GradedMonoid.GSMul A M]
  u : ∀ v : GradedMonoid M, (1 : GradedMonoid A) • v = v
  h : ∀ a b : GradedMonoid A, ∀ v : GradedMonoid M, (a*b) • v = a • b • v
  k : ∀ {i j} (a : A i) (b c : M j), s.smul a (b+c) = s.smul a b + s.smul a c
  z : ∀ {i j} (a : A i), s.smul a (0 : M j) = 0
  l : ∀ {i j} (a b : A i) (c : M j), s.smul (a+b) c = s.smul a c + s.smul b c
  t : ∀ {i j} (b : M j), s.smul (0 : A i) b = 0
  i : ℕ
  j : ℕ
  y : A i
  w : A i
  v : M j
/-- Homogeneous module action diagram. -/
noncomputable abbrev JQGradedModuleAssemblyInput : Type 1 :=
  JQGradedModuleAssemblyData
noncomputable abbrev JQGradedModuleAssemblyLaw0 (x : JQGradedModuleAssemblyInput) : Prop := letI := x.a; letI := x.m; letI := x.g; letI := x.s; letI := GradedMonoid.GMulAction.mk (A := x.A) (M := x.M) x.u x.h; letI := DirectSum.GdistribMulAction.mk (A := x.A) (M := x.M) x.k x.z; let q := DirectSum.Gmodule.mk (A := x.A) (M := x.M) x.l x.t; q.toGSMul.smul (x.y+x.w) x.v = x.s.smul x.y x.v + x.s.smul x.w x.v
end
section
open CategoryTheory
structure JQGradedScalarProductAssemblyData where
  A : ℕ → Type
  M : ℕ → Type
  f : ∀ {i j}, A i → M j → M (i +ᵥ j)
  i : ℕ
  j : ℕ
  a : A i
  y : M j
  v : M j
  h : Function.Injective (fun w : M j => f a w)
/-- Graded scalar product diagram. -/
noncomputable abbrev JQGradedScalarProductAssemblyInput : Type 1 :=
  JQGradedScalarProductAssemblyData
noncomputable abbrev JQGradedScalarProductAssemblyLaw0 (x : JQGradedScalarProductAssemblyInput) : Prop := let w := GradedMonoid.GSMul.mk (A := x.A) (M := x.M) x.f; w.smul x.a x.y = w.smul x.a x.v ↔ x.y = x.v
end
section
open CategoryTheory
structure JQHeterogeneousTranslationAssemblyData where
  A : Type
  B : Type
  C : Type
  v : A → B → C
  t : A
  h : Function.Injective (v t)
  y : B
  z : B
/-- Heterogeneous translation diagram. -/
noncomputable abbrev JQHeterogeneousTranslationAssemblyInput : Type 1 :=
  JQHeterogeneousTranslationAssemblyData
noncomputable abbrev JQHeterogeneousTranslationAssemblyLaw0 (x : JQHeterogeneousTranslationAssemblyInput) : Prop := let w := HVAdd.mk x.v; w.hVAdd x.t x.y = w.hVAdd x.t x.z ↔ x.y = x.z
end
section
open CategoryTheory
structure JQPointedProductAssemblyData where
  A : Type
  [m : Mul A]
  [o : One A]
  h : ∀ a : A, 1 * a = a
  k : ∀ a : A, a * 1 = a
  y : A
/-- Pointed multiplication diagram. -/
noncomputable abbrev JQPointedProductAssemblyInput : Type 1 :=
  JQPointedProductAssemblyData
noncomputable abbrev JQPointedProductAssemblyLaw0 (x : JQPointedProductAssemblyInput) : Prop := letI := x.m; letI := x.o; let w : MulOne x.A := MulOne.mk; @Mul.mul _ w.toMul (@One.one _ w.toOne) x.y = x.y ∧ @Mul.mul _ w.toMul x.y (@One.one _ w.toOne) = x.y
end
section
open CategoryTheory
structure JQQuotientFamilyAssemblyData where
  A : Type
  B : Type
  Q : B → Type
  f : ∀ b, A → Q b
  h : ∀ b, Function.Surjective (f b)
  b : B
/-- Indexed quotient family diagram. -/
noncomputable abbrev JQQuotientFamilyAssemblyInput : Type 1 :=
  JQQuotientFamilyAssemblyData
noncomputable abbrev JQQuotientFamilyAssemblyLaw0 (x : JQQuotientFamilyAssemblyInput) : Prop := let w := HasQuotient.mk (A := x.A) x.Q; ∀ y : w.Quotient x.b, ∃ a : x.A, x.f x.b a = y
end
section
open CategoryTheory
structure JQSpectralFiltrationAssemblyData where
  I : Type
  [t : Preorder I]
  K : Type
  c : ℤ → ComplexShape K
  b : ℤ
  d : K → ℤ
  u : ∀ r : ℤ, K → b ≤ r → I
  v : K → I
  w : K → I
  z : ∀ r : ℤ, K → b ≤ r → I
  l : ∀ r i e, u r i e ≤ v i
  m : ∀ i, v i ≤ w i
  n : ∀ r i e, w i ≤ z r i e
  h : ∀ r i j, (c r).Rel i j → b ≤ r → d i + 1 = d j
  p : ∀ r i j, (c r).Rel i j → ∀ e, u r i e = w j
  q : ∀ r i j, (c r).Rel i j → ∀ e, v i = z r j e
  a : ∀ r s i (e : b ≤ r) (g : r ≤ s), u s i (e.trans g) ≤ u r i e
  f : ∀ r s i (e : b ≤ r) (g : r ≤ s), z r i e ≤ z s i (e.trans g)
  y : ∀ r s i j, (c r).Rel i j → ∀ (hs : r + 1 = s) (e : b ≤ r), u s i (by omega) = v j
  x : ∀ r s i j, (c r).Rel i j → ∀ (hs : r + 1 = s) (e : b ≤ r), z s j (by omega) = w i
  r : ℤ
  i : K
  j : K
  g : (c r).Rel i j
  e : b ≤ r
/-- Spectral filtration index diagram. -/
noncomputable abbrev JQSpectralFiltrationAssemblyInput : Type 1 :=
  JQSpectralFiltrationAssemblyData
noncomputable abbrev JQSpectralFiltrationAssemblyLaw0 (x : JQSpectralFiltrationAssemblyInput) : Prop := letI := x.t; let w := CategoryTheory.Abelian.SpectralObject.SpectralSequenceDataCore.mk (c := x.c) (r₀ := x.b) x.d x.u x.v x.w x.z x.l x.m x.n x.h x.p x.q x.a x.f x.y x.x; w.deg x.i + 1 = w.deg x.j
end
/-- an element to be encoded as a singleton list -/
abbrev JBSingleEntryTreeCode : Type _ := Σ A : Type, A
noncomputable abbrev JBSingleEntryTreeCodeProperty (x : JBSingleEntryTreeCode) : Prop := by
  rcases x with ⟨A,x⟩
  exact let q : WType (WType.Listβ A) := WType.mk (WType.Listα.cons x) (fun _ => WType.mk WType.Listα.nil PEmpty.elim); WType.toList A q = [x]
/-- a pair of natural numbers whose sum is shifted by the terminal tree value -/
abbrev JBInitialNaturalTree : Type _ := ℕ × ℕ
noncomputable abbrev JBInitialNaturalTreeProperty (x : JBInitialNaturalTree) : Prop := by
  rcases x with ⟨n,m⟩
  exact let q : WType WType.Natβ := WType.mk WType.Natα.zero Empty.elim; WType.toNat q + (n+m) = n+m
/-- a set and one chosen member -/
abbrev JBTruncatedSetWitness : Type _ := Σ A : Type, Σ s : Set A, s
noncomputable abbrev JBTruncatedSetWitnessProperty (x : JBTruncatedSetWitness) : Prop := by
  rcases x with ⟨A,s,x⟩
  exact ∀ y, y ∈ (Semiquot.mk' s (Trunc.mk x)).s ↔ y ∈ s
/-- two sets and one point of each ambient type -/
abbrev JBProductMembershipTest : Type _ := Σ A : Type, Σ B : Type, Set A × Set B × A × B
noncomputable abbrev JBProductMembershipTestProperty (x : JBProductMembershipTest) : Prop := by
  rcases x with ⟨A,B,s,t,x,y⟩
  exact let p := @SProd.mk (Set A) (Set B) (Set (A × B)) Set.prod; (x,y) ∈ p.sprod s t ↔ x ∈ s ∧ y ∈ t
/-- a pair of natural numbers represented in an additive commutative monoid with one on the integers -/
abbrev JBNaturalAdditiveCasts : Type _ := ℕ × ℕ
noncomputable abbrev JBNaturalAdditiveCastsProperty (x : JBNaturalAdditiveCasts) : Prop := by
  rcases x with ⟨a,b⟩
  exact let p := @AddMonoidWithOne.mk ℤ _ _ _ rfl (fun _ => rfl); let q := @AddCommMonoidWithOne.mk ℤ p Int.add_comm; @NatCast.natCast ℤ q.toNatCast (a+b) = (a : ℤ) + (b : ℤ)
/-- a pair of integers viewed in the additive commutative group with one -/
abbrev JBIntegerAdditiveCasts : Type _ := ℤ × ℤ
noncomputable abbrev JBIntegerAdditiveCastsProperty (x : JBIntegerAdditiveCasts) : Prop := by
  rcases x with ⟨a,b⟩
  exact let q := @AddCommGroupWithOne.mk ℤ _ _ _ _ rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl); @IntCast.intCast ℤ q.toIntCast (a-b) = a-b
/-- a pair of integers represented using the additive group structure alone with one -/
abbrev JBIntegerSignedCasts : Type _ := ℤ × ℤ
noncomputable abbrev JBIntegerSignedCastsProperty (x : JBIntegerSignedCasts) : Prop := by
  rcases x with ⟨a,b⟩
  exact let q := @AddGroupWithOne.mk ℤ _ _ _ _ _ sub_eq_add_neg SubNegMonoid.zsmul_zero' SubNegMonoid.zsmul_succ' SubNegMonoid.zsmul_neg' neg_add_cancel (fun _ => rfl) (fun _ => rfl); @IntCast.intCast ℤ q.toIntCast (a-b) + b = a
/-- an equivalence of types and a point of its source -/
abbrev JBEquivalenceInversePoint : Type _ := Σ A : Type, Σ B : Type, (A ≃ B) × A
noncomputable abbrev JBEquivalenceInversePointProperty (x : JBEquivalenceInversePoint) : Prop := by
  rcases x with ⟨A,B,e,x⟩
  exact let q := @EquivLike.mk (A ≃ B) A B (fun f => f) (fun f => f.symm) (fun f => f.left_inv) (fun f => f.right_inv) (fun _ _ h _ => Equiv.ext (congrFun h)); q.inv e (e x) = x
/-- two subsets of a lattice and a test point -/
abbrev JBPointwiseSupValues : Type _ := Σ A : Type, Σ _s : Lattice A, Set A × Set A × A
noncomputable abbrev JBPointwiseSupValuesProperty (x : JBPointwiseSupValues) : Prop := by
  rcases x with ⟨A,h,s,t,x⟩
  exact letI := h; let q := @HasSups.mk (Set A) (Set.image2 (· ⊔ ·)); x ∈ q.sups s t ↔ ∃ a ∈ s, ∃ b ∈ t, a ⊔ b = x
/-- two subsets of a lattice and a test point -/
abbrev JBPointwiseInfValues : Type _ := Σ A : Type, Σ _s : Lattice A, Set A × Set A × A
noncomputable abbrev JBPointwiseInfValuesProperty (x : JBPointwiseInfValues) : Prop := by
  rcases x with ⟨A,h,s,t,x⟩
  exact letI := h; let q := @HasInfs.mk (Set A) (Set.image2 (· ⊓ ·)); x ∈ q.infs s t ↔ ∃ a ∈ s, ∃ b ∈ t, a ⊓ b = x
/-- two nonnegative rationals -/
abbrev JBRationalInclusionOrder : Type _ := ℚ≥0 × ℚ≥0
noncomputable abbrev JBRationalInclusionOrderProperty (x : JBRationalInclusionOrder) : Prop := by
  rcases x with ⟨a,b⟩
  exact let q : NNRatCast ℚ := NNRatCast.mk (fun t => t.val); @NNRat.cast ℚ q a ≤ @NNRat.cast ℚ q b ↔ a ≤ b
section DialecticaIdentityAction
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3451QData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : HasFiniteProducts C]
  [q : HasPullbacks C]
  X : C
  Y : C
  R : Subobject (X ⨯ Y)
abbrev JFNewCat3451QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3451QData C
open Classical in
noncomputable abbrev JFNewCat3451QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3451QInputOf C) : Prop := letI := S.p; letI := S.q; let a : Dial C := Dial.mk S.X S.Y S.R; let e : a ⟶ a := Dial.Hom.mk (𝟙 a.src) prod.snd (Dial.Hom.le (𝟙 a)); e.f = 𝟙 S.X
end DialecticaIdentityAction
section InnerHornLocalization
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3452QData (C : Type) [Leanify.Types.SmallCategory C] where
  F : SSet.{0} ⥤ C
  [h : F.IsLocalization SSet.innerHornInclusions]
  n : ℕ
  i : Fin (n + 3)
  a : 0 < i
  b : i < Fin.last (n + 2)
abbrev JFNewCat3452QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3452QData C
open Classical in
noncomputable abbrev JFNewCat3452QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3452QInputOf C) : Prop := letI := S.h; let member := @SSet.innerHornInclusions.intro; let e := Localization.isoOfHom S.F SSet.innerHornInclusions _ (@member S.n S.i S.a S.b); e.hom ≫ e.inv = 𝟙 _
end InnerHornLocalization
section AbelianImageQuotientLaw
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3453QData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Preadditive C]
  X : C
  Y : C
  f : X ⟶ Y
  t : Abelian.AbelianStruct f
abbrev JFNewCat3453QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3453QData C
open Classical in
noncomputable abbrev JFNewCat3453QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3453QInputOf C) : Prop := letI := S.a; let u : Abelian.AbelianStruct S.f := Abelian.AbelianStruct.mk S.t.kernelFork S.t.isLimitKernelFork S.t.cokernelCofork S.t.isColimitCokernelCofork S.t.image S.t.imageπ S.t.ι_imageπ S.t.imageIsCokernel S.t.imageι S.t.imageι_π S.t.imageIsKernel S.t.fac; u.imageπ ≫ u.imageι = S.f
end AbelianImageQuotientLaw
section ClassifierPullbackSquare
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3454QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  [m : Mono f]
  t : Subobject.Classifier C
abbrev JFNewCat3454QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3454QData C
open Classical in
noncomputable abbrev JFNewCat3454QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3454QInputOf C) : Prop := letI := S.m; let u : Subobject.Classifier C := Subobject.Classifier.mk S.t.Ω₀ S.t.Ω S.t.truth S.t.mono_truth S.t.χ₀ S.t.χ S.t.isPullback S.t.uniq; IsPullback S.f (u.χ₀ S.X) (u.χ S.f) u.truth
end ClassifierPullbackSquare
section DistinguishedRotationCriterion
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3455QData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Preadditive C]
  [z : HasZeroObject C]
  [s : HasShift C ℤ]
  [b : ∀ n : ℤ, (shiftFunctor C n).Additive]
  T : Pretriangulated.Triangle C
  t : Pretriangulated C
abbrev JFNewCat3455QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3455QData C
open Classical in
noncomputable abbrev JFNewCat3455QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3455QInputOf C) : Prop := letI := S.a; letI := S.z; letI := S.s; letI := S.b; let u : Pretriangulated C := Pretriangulated.mk S.t.distinguishedTriangles S.t.isomorphic_distinguished S.t.contractible_distinguished S.t.distinguished_cocone_triangle S.t.rotate_distinguished_triangle S.t.complete_distinguished_triangle_morphism; S.T ∈ u.distinguishedTriangles ↔ S.T.rotate ∈ u.distinguishedTriangles
end DistinguishedRotationCriterion
section TruncationAisleCriterion
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3456QData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Preadditive C]
  [z : HasZeroObject C]
  [s : HasShift C ℤ]
  [b : ∀ n : ℤ, (shiftFunctor C n).Additive]
  [p : Pretriangulated C]
  n : ℤ
  X : C
  t : Triangulated.TStructure C
abbrev JFNewCat3456QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3456QData C
open Classical in
noncomputable abbrev JFNewCat3456QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3456QInputOf C) : Prop := letI := S.a; letI := S.z; letI := S.s; letI := S.b; letI := S.p; let u : Triangulated.TStructure C := Triangulated.TStructure.mk S.t.le S.t.ge S.t.le_isClosedUnderIsomorphisms S.t.ge_isClosedUnderIsomorphisms S.t.le_shift S.t.ge_shift S.t.zero' S.t.le_zero_le S.t.ge_one_le S.t.exists_triangle_zero_one; u.le S.n S.X ↔ S.t.le S.n S.X
end TruncationAisleCriterion
section SpectralArrowDiagram
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3457QData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Preadditive C]
  [z : HasZeroObject C]
  [s : HasShift C ℤ]
  [b : ∀ n : ℤ, (shiftFunctor C n).Additive]
  [p : Pretriangulated C]
  I : Type
  [j : Leanify.Types.SmallCategory I]
  X : ComposableArrows I 1
  t : Triangulated.SpectralObject C I
abbrev JFNewCat3457QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3457QData C
open Classical in
noncomputable abbrev JFNewCat3457QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3457QInputOf C) : Prop := letI := S.a; letI := S.z; letI := S.s; letI := S.b; letI := S.p; letI := S.j; let u : Triangulated.SpectralObject C S.I := Triangulated.SpectralObject.mk S.t.ω₁ S.t.δ' S.t.distinguished'; u.ω₁.obj S.X = S.t.ω₁.obj S.X
end SpectralArrowDiagram
section SpectralMorphismComponent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3458QData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Preadditive C]
  [z : HasZeroObject C]
  [s : HasShift C ℤ]
  [b : ∀ n : ℤ, (shiftFunctor C n).Additive]
  [p : Pretriangulated C]
  I : Type
  [j : Leanify.Types.SmallCategory I]
  X : Triangulated.SpectralObject C I
  Y : Triangulated.SpectralObject C I
  f : X ⟶ Y
  A : ComposableArrows I 1
abbrev JFNewCat3458QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3458QData C
open Classical in
noncomputable abbrev JFNewCat3458QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3458QInputOf C) : Prop := letI := S.a; letI := S.z; letI := S.s; letI := S.b; letI := S.p; letI := S.j; let g : S.X ⟶ S.Y := Triangulated.SpectralObject.Hom.mk S.f.hom S.f.comm; g.hom.app S.A = S.f.hom.app S.A
end SpectralMorphismComponent
section HeartEssentialImage
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3459QData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Preadditive C]
  [z : HasZeroObject C]
  [s : HasShift C ℤ]
  [b : ∀ n : ℤ, (shiftFunctor C n).Additive]
  [p : Pretriangulated C]
  t : Triangulated.TStructure C
  H : Type
  [j : Leanify.Types.SmallCategory H]
  [d : Preadditive H]
  T : t.Heart H
abbrev JFNewCat3459QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3459QData C
open Classical in
noncomputable abbrev JFNewCat3459QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3459QInputOf C) : Prop := letI := S.a; letI := S.z; letI := S.s; letI := S.b; letI := S.p; letI := S.j; letI := S.d; let g : S.t.Heart S.H := Triangulated.TStructure.Heart.mk S.T.ι S.T.additive_ι S.T.full_ι S.T.faithful_ι S.T.essImage_eq_heart; g.ι.essImage = S.t.heart
end HeartEssentialImage
section GradedLeftIndexEquation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3460QData (C : Type) where
  B : Type
  D : Type
  J : Type
  I : Type
  r : C × B × D → J
  p : C × B → I
  q : I × D → J
  h : ∀ x : C × B × D, q (p (x.1,x.2.1),x.2.2) = r x
  x : C × B × D
abbrev JFNewCat3460QInputOf (C : Type) := JFNewCat3460QData C
open Classical in
noncomputable abbrev JFNewCat3460QLawOf {C : Type} (S : JFNewCat3460QInputOf C) : Prop := let t : GradedObject.BifunctorComp₁₂IndexData S.r := GradedObject.BifunctorComp₁₂IndexData.mk S.I S.p S.q S.h; t.q (t.p (S.x.1,S.x.2.1),S.x.2.2) = S.r S.x
end GradedLeftIndexEquation
section GradedRightIndexEquation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3461QData (C : Type) where
  B : Type
  D : Type
  J : Type
  I : Type
  r : C × B × D → J
  p : B × D → I
  q : C × I → J
  h : ∀ x : C × B × D, q (x.1,p x.2) = r x
  x : C × B × D
abbrev JFNewCat3461QInputOf (C : Type) := JFNewCat3461QData C
open Classical in
noncomputable abbrev JFNewCat3461QLawOf {C : Type} (S : JFNewCat3461QInputOf C) : Prop := let t : GradedObject.BifunctorComp₂₃IndexData S.r := GradedObject.BifunctorComp₂₃IndexData.mk S.I S.p S.q S.h; t.q (S.x.1,t.p S.x.2) = S.r S.x
end GradedRightIndexEquation
section GradedTriangleIndexEquation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3462QData (C : Type) where
  B : Type
  [z : Zero B]
  D : Type
  J : Type
  r : C × B × D → J
  q : C × D → J
  t : GradedObject.TriangleIndexData r q
  x : C × B × D
abbrev JFNewCat3462QInputOf (C : Type) := JFNewCat3462QData C
open Classical in
noncomputable abbrev JFNewCat3462QLawOf {C : Type} (S : JFNewCat3462QInputOf C) : Prop := letI := S.z; let t : GradedObject.TriangleIndexData S.r S.q := GradedObject.TriangleIndexData.mk S.t.p₁₂ S.t.hp₁₂ S.t.p₂₃ S.t.hp₂₃ S.t.h₁ S.t.h₃; S.q (t.p₁₂ (S.x.1,S.x.2.1),S.x.2.2) = S.q (S.x.1,t.p₂₃ S.x.2)
end GradedTriangleIndexEquation
section DayFunctorComponent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3463QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  V : Type
  [v : Leanify.Types.SmallCategory V]
  [n : MonoidalCategory V]
  F : MonoidalCategory.DayFunctor C V
  G : MonoidalCategory.DayFunctor C V
  f : F.functor ⟶ G.functor
  X : C
abbrev JFNewCat3463QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3463QData C
open Classical in
noncomputable abbrev JFNewCat3463QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3463QInputOf C) : Prop := letI := S.m; letI := S.v; letI := S.n; let g : S.F ⟶ S.G := MonoidalCategory.DayFunctor.Hom.mk S.f; g.natTrans.app S.X = S.f.app S.X
end DayFunctorComponent
section DayConvolutionValue
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3464QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  V : Type
  [v : Leanify.Types.SmallCategory V]
  [n : MonoidalCategory V]
  F : C ⥤ V
  G : C ⥤ V
  t : MonoidalCategory.DayConvolution F G
  X : C
abbrev JFNewCat3464QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3464QData C
open Classical in
noncomputable abbrev JFNewCat3464QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3464QInputOf C) : Prop := letI := S.m; letI := S.v; letI := S.n; let u : MonoidalCategory.DayConvolution S.F S.G := MonoidalCategory.DayConvolution.mk S.t.convolution S.t.unit S.t.isPointwiseLeftKanExtensionUnit; u.convolution.obj S.X = S.t.convolution.obj S.X
end DayConvolutionValue
section DayConvolutionUnitArrow
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3465QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  V : Type
  [v : Leanify.Types.SmallCategory V]
  [n : MonoidalCategory V]
  F : C ⥤ V
  t : MonoidalCategory.DayConvolutionUnit F
abbrev JFNewCat3465QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3465QData C
open Classical in
noncomputable abbrev JFNewCat3465QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3465QInputOf C) : Prop := letI := S.m; letI := S.v; letI := S.n; let u : MonoidalCategory.DayConvolutionUnit S.F := MonoidalCategory.DayConvolutionUnit.mk S.t.can S.t.isPointwiseLeftKanExtensionCan; u.can = S.t.can
end DayConvolutionUnitArrow
section DayInternalHomEvaluation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3466QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  V : Type
  [v : Leanify.Types.SmallCategory V]
  [n : MonoidalCategory V]
  [h : MonoidalClosed V]
  F : C ⥤ V
  G : C ⥤ V
  H : C ⥤ V
  t : MonoidalCategory.DayConvolutionInternalHom F G H
  X : C
  Y : C
abbrev JFNewCat3466QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3466QData C
open Classical in
noncomputable abbrev JFNewCat3466QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3466QInputOf C) : Prop := letI := S.m; letI := S.v; letI := S.n; letI := S.h; let u : MonoidalCategory.DayConvolutionInternalHom S.F S.G S.H := MonoidalCategory.DayConvolutionInternalHom.mk S.t.π S.t.hπ S.t.isLimitWedge S.t.map_comp_π; u.π S.X S.Y = S.t.π S.X S.Y
end DayInternalHomEvaluation
section MonoidalInductionComparison
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3467QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  V : Type
  [v : Leanify.Types.SmallCategory V]
  [n : MonoidalCategory V]
  F : V ⥤ C
  t : Monoidal.InducingFunctorData F
  X : V
  Y : V
abbrev JFNewCat3467QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3467QData C
open Classical in
noncomputable abbrev JFNewCat3467QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3467QInputOf C) : Prop := letI := S.m; letI := S.v; letI := S.n; let u : Monoidal.InducingFunctorData S.F := Monoidal.InducingFunctorData.mk S.t.μIso S.t.whiskerLeft_eq S.t.whiskerRight_eq S.t.tensorHom_eq S.t.εIso S.t.associator_eq S.t.leftUnitor_eq S.t.rightUnitor_eq; let e := u.μIso S.X S.Y; e.hom ≫ e.inv = 𝟙 _
end MonoidalInductionComparison
section CentralTwistAssociativity
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3468QData (C : Type) [Leanify.Types.SmallCategory C] where
  M : Type
  [a : AddCommMonoid M]
  [s : HasShift C M]
  t : TwistShiftData C M
  x : M
  y : M
  z : M
abbrev JFNewCat3468QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3468QData C
open Classical in
noncomputable abbrev JFNewCat3468QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3468QInputOf C) : Prop := letI := S.a; letI := S.s; let t : TwistShiftData C S.M := TwistShiftData.mk S.t.z S.t.z_zero_zero S.t.assoc S.t.commShift; t.z (S.x + S.y) S.z * t.z S.x S.y = t.z S.x (S.y + S.z) * t.z S.y S.z
end CentralTwistAssociativity
section BidegreeTwistNormalization
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3469QData (C : Type) [Leanify.Types.SmallCategory C] where
  M : Type
  [a : AddCommMonoid M]
  [s : HasShift C M]
  t : CommShift₂Setup C M
  x : M
  y : M
abbrev JFNewCat3469QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3469QData C
open Classical in
noncomputable abbrev JFNewCat3469QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3469QInputOf C) : Prop := letI := S.a; letI := S.s; let t : CommShift₂Setup C S.M := CommShift₂Setup.mk S.t.toTwistShiftData S.t.z_zero₁ S.t.z_zero₂ S.t.ε S.t.hε; t.z (0,S.x) (0,S.y) = 1
end BidegreeTwistNormalization
section ShiftSequenceZeroComparison
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3470QData (C : Type) [Leanify.Types.SmallCategory C] where
  M : Type
  [a : AddCommMonoid M]
  [s : HasShift C M]
  F : C ⥤ C
  t : F.ShiftSequence M
abbrev JFNewCat3470QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3470QData C
open Classical in
noncomputable abbrev JFNewCat3470QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3470QInputOf C) : Prop := letI := S.a; letI := S.s; let t : S.F.ShiftSequence S.M := Functor.ShiftSequence.mk S.t.sequence S.t.isoZero S.t.shiftIso S.t.shiftIso_zero S.t.shiftIso_add; t.isoZero.hom ≫ t.isoZero.inv = 𝟙 _
end ShiftSequenceZeroComparison
section CellAttachmentSquare
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3471QData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  A : I → C
  B : I → C
  f : ∀ i, A i ⟶ B i
  X : C
  Y : C
  p : X ⟶ Y
  i : I
  t : A i ⟶ X
  b : B i ⟶ Y
  w : t ≫ p = f i ≫ b
abbrev JFNewCat3471QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3471QData C
open Classical in
noncomputable abbrev JFNewCat3471QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3471QInputOf C) : Prop := let a : SmallObject.FunctorObjIndex S.f S.p := SmallObject.FunctorObjIndex.mk S.i S.t S.b S.w; a.t ≫ S.p = S.f a.i ≫ a.b
end CellAttachmentSquare
section CoverRelationSource
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3472QData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  X : C
  R : J.Cover X
  a : R.Arrow
  b : R.Arrow
  r : a.Relation b
abbrev JFNewCat3472QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3472QData C
open Classical in
noncomputable abbrev JFNewCat3472QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3472QInputOf C) : Prop := let t : S.R.Relation := GrothendieckTopology.Cover.Relation.mk (fst := S.a) (snd := S.b) S.r; t.fst = S.a
end CoverRelationSource
section IteratedPullbackProjection
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3473QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  B : C
  f : X ⟶ B
  g : Y ⟶ B
  h : Z ⟶ B
  a : ChosenPullback f g
  b : ChosenPullback g h
  c : ChosenPullback f h
  t : ChosenPullback₃ a b c
abbrev JFNewCat3473QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3473QData C
open Classical in
noncomputable abbrev JFNewCat3473QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3473QInputOf C) : Prop := let u : ChosenPullback₃ S.a S.b S.c := ChosenPullback₃.mk S.t.chosenPullback S.t.p S.t.p₁ S.t.p₃ S.t.l S.t.hp₁ S.t.hp₃; u.chosenPullback.p₁ ≫ S.a.p₁ = u.p₁
end IteratedPullbackProjection
section CospanBaseValue
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3474QData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Leanify.Types.SmallCategory A]
  B : Type
  [b : Leanify.Types.SmallCategory B]
  F : A ⥤ C
  G : B ⥤ C
  P : A ⥤ C
  Q : B ⥤ C
  t : CatCospanTransform F G P Q
  X : C
abbrev JFNewCat3474QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3474QData C
open Classical in
noncomputable abbrev JFNewCat3474QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3474QInputOf C) : Prop := letI := S.a; letI := S.b; let u : CatCospanTransform S.F S.G S.P S.Q := CatCospanTransform.mk S.t.left S.t.base S.t.right S.t.squareLeft S.t.squareRight; u.base.obj S.X = S.t.base.obj S.X
end CospanBaseValue
section CospanBaseTransformation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3475QData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Leanify.Types.SmallCategory A]
  B : Type
  [b : Leanify.Types.SmallCategory B]
  F : A ⥤ C
  G : B ⥤ C
  P : A ⥤ C
  Q : B ⥤ C
  t : CatCospanTransform F G P Q
  u : CatCospanTransform F G P Q
  g : CatCospanTransformMorphism t u
  X : C
abbrev JFNewCat3475QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3475QData C
open Classical in
noncomputable abbrev JFNewCat3475QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3475QInputOf C) : Prop := letI := S.a; letI := S.b; let v : CatCospanTransformMorphism S.t S.u := CatCospanTransformMorphism.mk S.g.left S.g.right S.g.base S.g.left_coherence S.g.right_coherence; v.base.app S.X = S.g.base.app S.X
end CospanBaseTransformation
section PresentationTotalSquare
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3476QData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [j : Leanify.Types.SmallCategory J]
  I : J → Type
  [a : ∀ j, Leanify.Types.SmallCategory (I j)]
  D : J ⥤ C
  P : ∀ j, ColimitPresentation (I j) (D.obj j)
  X : ColimitPresentation.Total P
  Y : ColimitPresentation.Total P
  f : ColimitPresentation.Total.Hom X Y
abbrev JFNewCat3476QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3476QData C
open Classical in
noncomputable abbrev JFNewCat3476QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3476QInputOf C) : Prop := letI := S.j; letI := S.a; let t : ColimitPresentation.Total.Hom S.X S.Y := ColimitPresentation.Total.Hom.mk S.f.base S.f.hom S.f.w; (S.P S.X.fst).ι.app S.X.snd ≫ S.D.map t.base = t.hom ≫ (S.P S.Y.fst).ι.app S.Y.snd
end PresentationTotalSquare
section FilteredPairComponent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3477QData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cᵒᵖ ⥤ Type
  B : Cᵒᵖ ⥤ Type
  f : A ⟶ B
  g : A ⟶ B
  t : IndParallelPairPresentation f g
  i : t.I
abbrev JFNewCat3477QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3477QData C
open Classical in
noncomputable abbrev JFNewCat3477QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3477QInputOf C) : Prop := letI := S.t.ℐ; letI := S.t.hI; let u : IndParallelPairPresentation S.f S.g := IndParallelPairPresentation.mk S.t.I S.t.F₁ S.t.F₂ S.t.ι₁ S.t.isColimit₁ S.t.ι₂ S.t.isColimit₂ S.t.φ S.t.ψ S.t.hf S.t.hg; u.φ.app S.i = S.t.φ.app S.i
end FilteredPairComponent
section PartialLiftSquare
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3478QData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [a : LinearOrder J]
  [b : OrderBot J]
  F : J ⥤ C
  c : Cocone F
  X : C
  Y : C
  p : X ⟶ Y
  f : F.obj ⊥ ⟶ X
  g : c.pt ⟶ Y
  j : J
  t : HasLiftingProperty.transfiniteComposition.SqStruct c p f g j
abbrev JFNewCat3478QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3478QData C
open Classical in
noncomputable abbrev JFNewCat3478QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3478QInputOf C) : Prop := letI := S.a; letI := S.b; let u : HasLiftingProperty.transfiniteComposition.SqStruct S.c S.p S.f S.g S.j := HasLiftingProperty.transfiniteComposition.SqStruct.mk S.t.f' S.t.w₁ S.t.w₂; u.f' ≫ S.p = S.c.ι.app S.j ≫ S.g
end PartialLiftSquare
section SuccessorRestrictionValue
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3479QData (C : Type) where
  [a : LinearOrder C]
  [b : SuccOrder C]
  F : Cᵒᵖ ⥤ Type
  t : F.WellOrderInductionData
  i : C
  h : ¬IsMax i
  x : F.obj (op i)
abbrev JFNewCat3479QInputOf (C : Type) := JFNewCat3479QData C
open Classical in
noncomputable abbrev JFNewCat3479QLawOf {C : Type} (S : JFNewCat3479QInputOf C) : Prop := letI := S.a; letI := S.b; let u : S.F.WellOrderInductionData := Functor.WellOrderInductionData.mk S.t.succ S.t.map_succ S.t.lift S.t.map_lift; S.F.map (homOfLE (Order.le_succ S.i)).op (u.succ S.i S.h S.x) = S.x
end SuccessorRestrictionValue
section InitialRestrictionValue
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3480QData (C : Type) where
  [a : LinearOrder C]
  [b : SuccOrder C]
  F : Cᵒᵖ ⥤ Type
  t : F.WellOrderInductionData
  [c : OrderBot C]
  i : C
  x : F.obj (op ⊥)
  e : t.Extension x i
abbrev JFNewCat3480QInputOf (C : Type) := JFNewCat3480QData C
open Classical in
noncomputable abbrev JFNewCat3480QLawOf {C : Type} (S : JFNewCat3480QInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.c; let u : S.t.Extension S.x S.i := Functor.WellOrderInductionData.Extension.mk S.e.val S.e.map_zero S.e.map_succ S.e.map_limit; S.F.map (homOfLE (bot_le : ⊥ ≤ S.i)).op u.val = S.x
end InitialRestrictionValue
section InitialIterationObject
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3481QData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [a : LinearOrder J]
  [b : SuccOrder J]
  [c : OrderBot J]
  [d : HasIterationOfShape J C]
  [w : WellFoundedLT J]
  T : SmallObject.SuccStruct C
  j : J
  t : T.Iteration j
abbrev JFNewCat3481QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3481QData C
open Classical in
noncomputable abbrev JFNewCat3481QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3481QInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.c; letI := S.d; letI := S.w; let u : S.T.Iteration S.j := SmallObject.SuccStruct.Iteration.mk S.t.F S.t.obj_bot S.t.arrowSucc_eq S.t.arrowMap_limit; u.F.obj ⟨⊥,bot_le⟩ = S.T.X₀
end InitialIterationObject
section
structure JBSequenceEncodingOf (E : Type) [MetricSpace E] where
  f : ℕ → E → E
  h : Pairwise fun x y => ∃ i, f i x ≠ f i y
  x : E
  i : ℕ
variable {E : Type} [MetricSpace E]
noncomputable abbrev JBSequenceEncodingFirstOf (z : JBSequenceEncodingOf E) : E :=
  Metric.PiNatEmbed.embed E (fun _ : ℕ => E) z.f (Metric.PiNatEmbed.toPiNat (f := z.f) z.x) z.i
noncomputable abbrev JBSequenceEncodingSecondOf (z : JBSequenceEncodingOf E) : E :=
  z.f z.i z.x
noncomputable abbrev JBSequenceEncodingTest0Of (z : JBSequenceEncodingOf E) : Prop :=
  ∀ y, Metric.PiNatEmbed.embed E (fun _ : ℕ => E) z.f (Metric.PiNatEmbed.toPiNat (f := z.f) z.x) = Metric.PiNatEmbed.embed E (fun _ : ℕ => E) z.f (Metric.PiNatEmbed.toPiNat y) → z.x = y
end
section
structure JBMultiplierIdentityOf (E : Type) [TopologicalSpace E] where
  d : DoubleCentralizer ℂ ℂ
  a : ℂ
  b : ℂ
  g : ContinuousMap ℂ E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBMultiplierIdentityFirstOf (z : JBMultiplierIdentityOf E) : E :=
  z.g ((DoubleCentralizer.mk z.d.toProd z.d.central).fst z.a)
noncomputable abbrev JBMultiplierIdentitySecondOf (z : JBMultiplierIdentityOf E) : E :=
  z.g (z.d.fst z.a)
noncomputable abbrev JBMultiplierIdentityTest0Of (z : JBMultiplierIdentityOf E) : Prop :=
  (DoubleCentralizer.mk z.d.toProd z.d.central).snd z.a * z.b = z.a * (DoubleCentralizer.mk z.d.toProd z.d.central).fst z.b
end
section
structure JBOperatorBicommutantOf (E : Type) [TopologicalSpace E] where
  d : VonNeumannAlgebra ℂ
  f : ContinuousMap E (ℂ →L[ℂ] ℂ)
  h : ∀ t, f t ∈ d
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBOperatorBicommutantPointOf (z : JBOperatorBicommutantOf E) : E :=
  z.x
noncomputable abbrev JBOperatorBicommutantTest0Of (z : JBOperatorBicommutantOf E) : Prop :=
  z.f z.x * z.f z.x ∈ VonNeumannAlgebra.mk z.d.toStarSubalgebra z.d.centralizer_centralizer'
noncomputable abbrev JBOperatorBicommutantTest1Of (z : JBOperatorBicommutantOf E) : Prop :=
  star (z.f z.x) ∈ VonNeumannAlgebra.mk z.d.toStarSubalgebra z.d.centralizer_centralizer'
end
section
structure JBPregroupoidRestrictionOf (E : Type) [TopologicalSpace E] where
  p : Pregroupoid E
  x : E
  u : Set E
  hu : IsOpen u
  hx : x ∈ u
  f : E → E
  g : E → E
  h : ∀ t ∈ u, g t = f t
  hf : p.property f u
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBPregroupoidRestrictionPointOf (z : JBPregroupoidRestrictionOf E) : E :=
  z.x
noncomputable abbrev JBPregroupoidRestrictionTest0Of (z : JBPregroupoidRestrictionOf E) : Prop :=
  (Pregroupoid.mk z.p.property z.p.comp z.p.id_mem z.p.locality z.p.congr).property z.g z.u
noncomputable abbrev JBPregroupoidRestrictionTest1Of (z : JBPregroupoidRestrictionOf E) : Prop :=
  (Pregroupoid.mk z.p.property z.p.comp z.p.id_mem z.p.locality z.p.congr).property id Set.univ
end
section
structure JBBesselObservationOf (E : Type) [TopologicalSpace E] where
  s : ℝ
  f : BesselPotentialSpace ℝ ℂ s 2
  g : ContinuousMap ℝ E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBBesselObservationFirstOf (z : JBBesselObservationOf E) : E :=
  z.g ‖(BesselPotentialSpace.mk (s := z.s) (p := 2) z.f.toDistr z.f.toLp z.f.bessel_toDistr_eq_toLp).toLp‖
noncomputable abbrev JBBesselObservationSecondOf (z : JBBesselObservationOf E) : E :=
  z.g ‖z.f.toLp‖
noncomputable abbrev JBBesselObservationTest0Of (z : JBBesselObservationOf E) : Prop :=
  (BesselPotentialSpace.mk (s := z.s) (p := 2) z.f.toDistr z.f.toLp z.f.bessel_toDistr_eq_toLp).toDistr.MemSobolev z.s 2
end
section
structure JBMetricGluingInclusionOf (E : Type) [MetricSpace E] where
  f : E → E
  h : Isometry f
  x : E
  y : E
variable {E : Type} [MetricSpace E]
noncomputable abbrev JBMetricGluingInclusionFirstOf (z : JBMetricGluingInclusionOf E) : E :=
  (GromovHausdorff.AuxGluingStruct.mk E (inferInstance : MetricSpace E) z.f z.h).embed z.x
noncomputable abbrev JBMetricGluingInclusionSecondOf (z : JBMetricGluingInclusionOf E) : E :=
  z.f z.x
noncomputable abbrev JBMetricGluingInclusionTest0Of (z : JBMetricGluingInclusionOf E) : Prop :=
  dist ((GromovHausdorff.AuxGluingStruct.mk E (inferInstance : MetricSpace E) z.f z.h).embed z.x) ((GromovHausdorff.AuxGluingStruct.mk E (inferInstance : MetricSpace E) z.f z.h).embed z.y) = dist z.x z.y
end
section
structure JBPresentedChartsOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : ModelWithCorners ℝ E E
  f : E → E
  x : E
  P : (E → E) → OpenPartialHomeomorph E E → OpenPartialHomeomorph E E → Prop
  d : Manifold.LocalPresentationAt I I 1 f x P
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBPresentedChartsFirstOf (z : JBPresentedChartsOf E) : E :=
  OpenPartialHomeomorph.extend (Manifold.LocalPresentationAt.mk (I := z.I) (J := z.I) (n := 1) (f := z.f) (x := z.x) (P := z.P) z.d.domChart z.d.codChart z.d.mem_domChart_source z.d.mem_codChart_source z.d.domChart_mem_maximalAtlas z.d.codChart_mem_maximalAtlas z.d.source_subset_preimage_source z.d.property).domChart z.I z.x
noncomputable abbrev JBPresentedChartsSecondOf (z : JBPresentedChartsOf E) : E :=
  z.I (z.d.domChart z.x)
noncomputable abbrev JBPresentedChartsTest0Of (z : JBPresentedChartsOf E) : Prop :=
  (Manifold.LocalPresentationAt.mk (I := z.I) (J := z.I) (n := 1) (f := z.f) (x := z.x) (P := z.P) z.d.domChart z.d.codChart z.d.mem_domChart_source z.d.mem_codChart_source z.d.domChart_mem_maximalAtlas z.d.codChart_mem_maximalAtlas z.d.source_subset_preimage_source z.d.property).domChart ∈ IsManifold.maximalAtlas z.I 1 E
noncomputable abbrev JBPresentedChartsTest1Of (z : JBPresentedChartsOf E) : Prop :=
  ModelWithCorners.symm z.I (OpenPartialHomeomorph.extend (Manifold.LocalPresentationAt.mk (I := z.I) (J := z.I) (n := 1) (f := z.f) (x := z.x) (P := z.P) z.d.domChart z.d.codChart z.d.mem_domChart_source z.d.mem_codChart_source z.d.domChart_mem_maximalAtlas z.d.codChart_mem_maximalAtlas z.d.source_subset_preimage_source z.d.property).domChart z.I z.x) = z.d.domChart z.x
end
section
structure JBSingularImageOf (E : Type) [TopologicalSpace E] where
  I : ModelWithCorners ℝ ℝ ℝ
  d : SingularManifold.{0} E 1 I
  a : d.M
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBSingularImageFirstOf (z : JBSingularImageOf E) : E :=
  (SingularManifold.mk (I := z.I) (k := 1) z.d.M z.d.f z.d.hf).f z.a
noncomputable abbrev JBSingularImageSecondOf (z : JBSingularImageOf E) : E :=
  z.d.f z.a
noncomputable abbrev JBSingularImageTest0Of (z : JBSingularImageOf E) : Prop :=
  IsCompact (Set.range (SingularManifold.mk (I := z.I) (k := 1) z.d.M z.d.f z.d.hf).f)
end
section
structure JBPartialShrinkingOf (E : Type) [TopologicalSpace E] where
  u : ℕ → Set E
  h : ∀ i, IsOpen (u i)
  s : Set E
  P : Set E → Prop
  d : ShrinkingLemma.PartialRefinement u s P
  i : ℕ
  hi : i ∈ d.carrier
  x : E
  hx : x ∈ s
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBPartialShrinkingPointOf (z : JBPartialShrinkingOf E) : E :=
  z.x
noncomputable abbrev JBPartialShrinkingTest0Of (z : JBPartialShrinkingOf E) : Prop :=
  ∃ i, z.x ∈ (ShrinkingLemma.PartialRefinement.mk (u := z.u) (s := z.s) (p := z.P) z.d.toFun z.d.carrier z.d.isOpen z.d.subset_iUnion z.d.closure_subset z.d.pred_of_mem z.d.apply_eq).toFun i
noncomputable abbrev JBPartialShrinkingTest1Of (z : JBPartialShrinkingOf E) : Prop :=
  closure ((ShrinkingLemma.PartialRefinement.mk (u := z.u) (s := z.s) (p := z.P) z.d.toFun z.d.carrier z.d.isOpen z.d.subset_iUnion z.d.closure_subset z.d.pred_of_mem z.d.apply_eq).toFun z.i) ⊆ z.u z.i
end
section
structure JBFiniteDiagramImageOf (E : Type) [TopologicalSpace E] where
  d : LightDiagram'.{0}
  a : d.toProfinite
  g : ContinuousMap d.toProfinite E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBFiniteDiagramImageFirstOf (z : JBFiniteDiagramImageOf E) : E :=
  z.g (show (LightDiagram.mk (LightDiagram'.toLightFunctor.obj (LightDiagram'.mk z.d.diagram)).diagram (LightDiagram'.toLightFunctor.obj (LightDiagram'.mk z.d.diagram)).cone (LightDiagram'.toLightFunctor.obj (LightDiagram'.mk z.d.diagram)).isLimit).toProfinite from z.a)
noncomputable abbrev JBFiniteDiagramImageSecondOf (z : JBFiniteDiagramImageOf E) : E :=
  z.g z.a
noncomputable abbrev JBFiniteDiagramImageTest0Of (z : JBFiniteDiagramImageOf E) : Prop :=
  ∀ n, (LightDiagram.mk (LightDiagram'.toLightFunctor.obj (LightDiagram'.mk z.d.diagram)).diagram (LightDiagram'.toLightFunctor.obj (LightDiagram'.mk z.d.diagram)).cone (LightDiagram'.toLightFunctor.obj (LightDiagram'.mk z.d.diagram)).isLimit).cone.π.app n = (LightDiagram'.toLightFunctor.obj z.d).cone.π.app n
end
section
structure JBPairDeformationOf (E : Type) [TopologicalSpace E] where
  X : TopPair.{0}
  Y : TopPair.{0}
  f : Quiver.Hom X Y
  g : Quiver.Hom X Y
  h : E → TopPair.Homotopy f g
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBPairDeformationPointOf (z : JBPairDeformationOf E) : E :=
  z.x
noncomputable abbrev JBPairDeformationTest0Of (z : JBPairDeformationOf E) : Prop :=
  (TopPair.Homotopy.mk (f := z.f) (g := z.g) (z.h z.x).fst (z.h z.x).snd (z.h z.x).w).symm.symm = z.h z.x
noncomputable abbrev JBPairDeformationTest1Of (z : JBPairDeformationOf E) : Prop :=
  ∃ h : TopPair.Homotopy z.g z.f, h.symm = (TopPair.Homotopy.mk (f := z.f) (g := z.g) (z.h z.x).fst (z.h z.x).snd (z.h z.x).w)
end
section
structure JBRealStandardSubspaceOf (E : Type) [TopologicalSpace E] where
  s : StandardSubspace ℂ
  g : ContinuousMap E ℂ
  x : E
  h : g x ∈ s.toClosedSubmodule
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBRealStandardSubspacePointOf (z : JBRealStandardSubspaceOf E) : E :=
  z.x
noncomputable abbrev JBRealStandardSubspaceTest0Of (z : JBRealStandardSubspaceOf E) : Prop :=
  z.g z.x + z.g z.x ∈ (StandardSubspace.mk z.s.toClosedSubmodule z.s.IsSeparating z.s.IsCyclic).toClosedSubmodule
noncomputable abbrev JBRealStandardSubspaceTest1Of (z : JBRealStandardSubspaceOf E) : Prop :=
  -z.g z.x ∈ (StandardSubspace.mk z.s.toClosedSubmodule z.s.IsSeparating z.s.IsCyclic).toClosedSubmodule
end
section
structure JBCharacteristicDiscOf (E : Type) [TopologicalSpace E] where
  s : Set E
  d : Topology.CWComplex s
  x : E
  hx : x ∈ s
  n : ℕ
  i : @Topology.CWComplex.cell E _ s d n
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBCharacteristicDiscPointOf (z : JBCharacteristicDiscOf E) : E :=
  z.x
noncomputable abbrev JBCharacteristicDiscTest0Of (z : JBCharacteristicDiscOf E) : Prop :=
  (@Topology.CWComplex.map E _ z.s (Topology.CWComplex.mk (C := z.s) (@Topology.CWComplex.cell E _ z.s z.d) (@Topology.CWComplex.map E _ z.s z.d) (@Topology.CWComplex.source_eq E _ z.s z.d) (@Topology.CWComplex.continuousOn E _ z.s z.d) (@Topology.CWComplex.continuousOn_symm E _ z.s z.d) (@Topology.CWComplex.pairwiseDisjoint' E _ z.s z.d) (@Topology.CWComplex.mapsTo' E _ z.s z.d) (@Topology.CWComplex.closed' E _ z.s z.d) (@Topology.CWComplex.union' E _ z.s z.d)) z.n z.i).source = Metric.ball 0 1
noncomputable abbrev JBCharacteristicDiscTest1Of (z : JBCharacteristicDiscOf E) : Prop :=
  ContinuousOn (@Topology.CWComplex.map E _ z.s (Topology.CWComplex.mk (C := z.s) (@Topology.CWComplex.cell E _ z.s z.d) (@Topology.CWComplex.map E _ z.s z.d) (@Topology.CWComplex.source_eq E _ z.s z.d) (@Topology.CWComplex.continuousOn E _ z.s z.d) (@Topology.CWComplex.continuousOn_symm E _ z.s z.d) (@Topology.CWComplex.pairwiseDisjoint' E _ z.s z.d) (@Topology.CWComplex.mapsTo' E _ z.s z.d) (@Topology.CWComplex.closed' E _ z.s z.d) (@Topology.CWComplex.union' E _ z.s z.d)) z.n z.i) (Metric.closedBall 0 1)
end
section ReducedWordExtension
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3482QData (C : Type) where
  t : FreeMonoidalCategory.NormalMonoidalObject C
  x : C
abbrev JFNewCat3482QInputOf (C : Type) := JFNewCat3482QData C
open Classical in
noncomputable abbrev JFNewCat3482QLawOf {C : Type} (S : JFNewCat3482QInputOf C) : Prop := FreeMonoidalCategory.normalizeObj (FreeMonoidalCategory.of S.x) S.t = FreeMonoidalCategory.NormalMonoidalObject.tensor S.t S.x
end ReducedWordExtension
section FreeGroupoidCancellation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3483QData (C : Type) where
  [q : Quiver.{0} C]
  X : Quiver.Symmetrify C
  Y : Quiver.Symmetrify C
  f : X ⟶ Y
abbrev JFNewCat3483QInputOf (C : Type) := JFNewCat3483QData C
open Classical in
noncomputable abbrev JFNewCat3483QLawOf {C : Type} (S : JFNewCat3483QInputOf C) : Prop := letI := S.q; let rule := @Quiver.FreeGroupoid.redStep.step; let r := @Quiver.FreeGroupoid.redStep C S.q; let f := 𝟙 ((Paths.of (Quiver.Symmetrify C)).obj S.X); let red := @Subtype.mk _ (fun g => r f g) _ (@rule C S.q S.X S.Y S.f); let Q := CategoryTheory.Quotient.functor r; Q.map f = Q.map red.val
end FreeGroupoidCancellation
section DoldKanComponentValue
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3484QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : SimplicialObject C
  n : ℕ
  Z : C
  a : X.obj (op (SimplexCategory.mk (n + 1))) ⟶ Z
  b : Fin (n + 1) → (X.obj (op (SimplexCategory.mk n)) ⟶ Z)
  i : Fin (n + 1)
abbrev JFNewCat3484QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3484QData C
open Classical in
noncomputable abbrev JFNewCat3484QMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3484QInputOf C) : S.X.obj (op (SimplexCategory.mk S.n)) ⟶ S.Z := let t : AlgebraicTopology.DoldKan.MorphComponents S.X S.n S.Z := AlgebraicTopology.DoldKan.MorphComponents.mk S.a S.b; t.b S.i
open Classical in
noncomputable abbrev JFNewCat3484QImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3484QInputOf C) : S.X.obj (op (SimplexCategory.mk S.n)) ⟶ S.Z := S.b S.i
end DoldKanComponentValue
section EdgeInverseValue
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3485QData (C : Type) where
  F : C → SSet.{0}
  i : C
  x : (F i).obj (op (SimplexCategory.mk 0))
  y : (F i).obj (op (SimplexCategory.mk 0))
  f : SSet.Edge x y
  g : SSet.Edge y x
  p : f.CompStruct g (SSet.Edge.id x)
  q : g.CompStruct f (SSet.Edge.id y)
abbrev JFNewCat3485QInputOf (C : Type) := JFNewCat3485QData C
open Classical in
noncomputable abbrev JFNewCat3485QLawOf {C : Type} (S : JFNewCat3485QInputOf C) : Prop := let t : S.f.InvStruct := SSet.Edge.InvStruct.mk S.g S.p S.q; t.inv = S.g
end EdgeInverseValue
section SegalConcatenationTail
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3486QData (C : Type) where
  F : C → SSet.{0}
  i : C
  n : ℕ
  t : (F i).StrictSegalCore n
  x : (F i).obj (op (SimplexCategory.mk 1))
  y : (F i).obj (op (SimplexCategory.mk n))
  h : (F i).δ 0 x = (F i).map (SimplexCategory.const _ _ 0).op y
abbrev JFNewCat3486QInputOf (C : Type) := JFNewCat3486QData C
open Classical in
noncomputable abbrev JFNewCat3486QLawOf {C : Type} (S : JFNewCat3486QInputOf C) : Prop := let t : (S.F S.i).StrictSegalCore S.n := SSet.StrictSegalCore.mk S.t.concat S.t.map_mkOfSucc_zero_concat S.t.δ₀_concat S.t.injective; (S.F S.i).δ 0 (t.concat S.x S.y S.h) = S.y
end SegalConcatenationTail
section SimplicialMatchingFace
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3487QData (C : Type) where
  F : C → SSet.{0}
  i : C
  A : (F i).Subcomplex
  t : SSet.Subcomplex.PairingCore.{0,0} A
  j : t.ι
abbrev JFNewCat3487QInputOf (C : Type) := JFNewCat3487QData C
open Classical in
noncomputable abbrev JFNewCat3487QLawOf {C : Type} (S : JFNewCat3487QInputOf C) : Prop := let t : SSet.Subcomplex.PairingCore.{0,0} S.A := SSet.Subcomplex.PairingCore.mk S.t.ι S.t.dim S.t.simplex S.t.index S.t.nonDegenerate₁ S.t.nonDegenerate₂ S.t.notMem₁ S.t.notMem₂ S.t.injective_type₁' S.t.injective_type₂' S.t.type₁_ne_type₂' S.t.surjective'; (S.F S.i).δ (t.index S.j) (t.simplex S.j) ∈ (S.F S.i).nonDegenerate (t.dim S.j)
end SimplicialMatchingFace
section SimplicialProductMatchingDimension
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3488QData (C : Type) where
  m : C → ℕ
  i : C
  k : Fin (m i + 1)
  n : ℕ
  t : SSet.prodStdSimplex.pairingCore.Type₁.{0} k n
abbrev JFNewCat3488QInputOf (C : Type) := JFNewCat3488QData C
open Classical in
noncomputable abbrev JFNewCat3488QLawOf {C : Type} (S : JFNewCat3488QInputOf C) : Prop := let t : SSet.prodStdSimplex.pairingCore.Type₁.{0} S.k S.n := SSet.prodStdSimplex.pairingCore.Type₁.mk S.t.x S.t.d S.t.hd S.t.index S.t.isIndex; t.x.dim = t.d + 1
end SimplicialProductMatchingDimension
section PathTargetAgreement
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3489QData (C : Type) where
  F : C → SSet.Truncated.{0} 1
  i : C
  n : ℕ
  p : (F i).Path₁ n
  j : Fin n
abbrev JFNewCat3489QInputOf (C : Type) := JFNewCat3489QData C
open Classical in
noncomputable abbrev JFNewCat3489QLawOf {C : Type} (S : JFNewCat3489QInputOf C) : Prop := let p : (S.F S.i).Path₁ S.n := SSet.Truncated.Path₁.mk S.p.vertex S.p.arrow S.p.arrow_src S.p.arrow_tgt; (S.F S.i).map (SimplexCategory.Truncated.Hom.tr (SimplexCategory.δ (0 : Fin 2)) (by decide) (by decide)).op (p.arrow S.j) = p.vertex S.j.succ
end PathTargetAgreement
section TruncatedCompositionRelation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3490QData (C : Type) where
  F : C → SSet.Truncated.{0} 2
  i : C
  x : (F i).obj (op ⟨SimplexCategory.mk 0, by decide⟩)
  y : (F i).obj (op ⟨SimplexCategory.mk 0, by decide⟩)
  z : (F i).obj (op ⟨SimplexCategory.mk 0, by decide⟩)
  a : SSet.Truncated.Edge x y
  b : SSet.Truncated.Edge y z
  c : SSet.Truncated.Edge x z
  h : a.CompStruct b c
abbrev JFNewCat3490QInputOf (C : Type) := JFNewCat3490QData C
open Classical in
noncomputable abbrev JFNewCat3490QLawOf {C : Type} (S : JFNewCat3490QInputOf C) : Prop := let rule := @SSet.OneTruncation₂.HoRel₂.of_compStruct; let V := S.F S.i; let Q := CategoryTheory.Quotient.functor (SSet.OneTruncation₂.HoRel₂ V); let f := (Cat.FreeRefl.quotientFunctor (SSet.OneTruncation₂ V)).map (Quiver.Hom.toPath S.a ≫ Quiver.Hom.toPath S.b); let red := @Subtype.mk _ (fun g => SSet.OneTruncation₂.HoRel₂ V f g) _ (@rule V S.x S.y S.z S.a S.b S.c S.h); Q.map f = Q.map red.val
end TruncatedCompositionRelation
section SmallDiagramEndpoints
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3491QData (C : Type) [Leanify.Types.SmallCategory C] where
  k : Cardinal.{0}
  t : IsCardinalFiltered.exists_cardinal_directed.Diagram C k
  X : C
  Y : C
  f : X ⟶ Y
  h : t.W f
abbrev JFNewCat3491QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3491QData C
open Classical in
noncomputable abbrev JFNewCat3491QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3491QInputOf C) : Prop := let t : IsCardinalFiltered.exists_cardinal_directed.Diagram C S.k := IsCardinalFiltered.exists_cardinal_directed.Diagram.mk S.t.W S.t.P S.t.src S.t.tgt S.t.hW S.t.hP; t.P S.X ∧ t.P S.Y
end SmallDiagramEndpoints
section SmallDiagramTerminalLift
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3492QData (C : Type) [Leanify.Types.SmallCategory C] where
  k : Cardinal.{0}
  D : IsCardinalFiltered.exists_cardinal_directed.Diagram C k
  Y : C
  t : D.IsTerminal Y
  X : C
  h : D.P X
  f : X ⟶ Y
  w : D.W f
abbrev JFNewCat3492QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3492QData C
open Classical in
noncomputable abbrev JFNewCat3492QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3492QInputOf C) : Prop := let t : S.D.IsTerminal S.Y := IsCardinalFiltered.exists_cardinal_directed.Diagram.IsTerminal.mk S.t.prop_id S.t.lift S.t.hlift S.t.uniq S.t.comm; t.lift S.h = S.f
end SmallDiagramTerminalLift
section SmallDiagramUniqueVertex
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3493QData (C : Type) [Leanify.Types.SmallCategory C] where
  k : Cardinal.{0}
  D : IsCardinalFiltered.exists_cardinal_directed.Diagram C k
  X : C
  t : D.IsTerminal X
  h : ∀ Y, D.IsTerminal Y → Y = X
  Y : C
  u : D.IsTerminal Y
abbrev JFNewCat3493QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3493QData C
open Classical in
noncomputable abbrev JFNewCat3493QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3493QInputOf C) : Prop := let t : IsCardinalFiltered.exists_cardinal_directed.DiagramWithUniqueTerminal C S.k := IsCardinalFiltered.exists_cardinal_directed.DiagramWithUniqueTerminal.mk S.D S.X S.t S.h; S.Y = t.top
end SmallDiagramUniqueVertex
section CanonicalStructureArrow
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3494QData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  B : C
  t : OverClass X B
abbrev JFNewCat3494QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3494QData C
open Classical in
noncomputable abbrev JFNewCat3494QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3494QInputOf C) : Prop := letI := S.t; let u : CanonicallyOverClass S.X S.B := CanonicallyOverClass.mk; u.toOverClass.hom = S.t.hom
end CanonicalStructureArrow
section FiberProjectionConstant
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3495QData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  p : D ⥤ C
  t : HasFibers.{0,0} p
  X : C
abbrev JFNewCat3495QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3495QData C
open Classical in
noncomputable abbrev JFNewCat3495QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3495QInputOf C) : Prop := letI := S.d; let t : HasFibers.{0,0} S.p := HasFibers.mk S.t.Fib S.t.category S.t.ι S.t.comp_const S.t.equiv; letI := t.category S.X; t.ι S.X ⋙ S.p = (Functor.const (t.Fib S.X)).obj S.X
end FiberProjectionConstant
section DistinctChartGluingInvolution
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3496QData (C : Type) [Leanify.Types.SmallCategory C] where
  t : GlueData' C
  i : t.J
  j : t.J
  h : i ≠ j
abbrev JFNewCat3496QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3496QData C
open Classical in
noncomputable abbrev JFNewCat3496QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3496QInputOf C) : Prop := let t : GlueData' C := GlueData'.mk S.t.J S.t.U S.t.V S.t.f S.t.f_mono S.t.f_hasPullback S.t.t S.t.t' S.t.t_fac S.t.t_inv S.t.cocycle; t.t S.i S.j S.h ≫ t.t S.j S.i S.h.symm = 𝟙 _
end DistinctChartGluingInvolution
section SchemeChartOpenArrow
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3497QData (C : Type) where
  F : C → AlgebraicGeometry.Scheme.GlueData.{0}
  i : C
  x : (F i).J
  y : (F i).J
abbrev JFNewCat3497QInputOf (C : Type) := JFNewCat3497QData C
open Classical in
noncomputable abbrev JFNewCat3497QLawOf {C : Type} (S : JFNewCat3497QInputOf C) : Prop := let u := S.F S.i; let t := AlgebraicGeometry.Scheme.GlueData.mk u.toGlueData u.f_open; AlgebraicGeometry.IsOpenImmersion (t.f S.x S.y)
end SchemeChartOpenArrow
section DirectedCoverTransition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3498QData (C : Type) where
  F : C → AlgebraicGeometry.Scheme.{0}
  i : C
  U : AlgebraicGeometry.Scheme.OpenCover.{0} (F i)
  [j : Leanify.Types.SmallCategory U.I₀]
  t : AlgebraicGeometry.Scheme.Cover.LocallyDirected U
  x : U.I₀
  y : U.I₀
  f : x ⟶ y
abbrev JFNewCat3498QInputOf (C : Type) := JFNewCat3498QData C
open Classical in
noncomputable abbrev JFNewCat3498QLawOf {C : Type} (S : JFNewCat3498QInputOf C) : Prop := letI := S.j; let t : AlgebraicGeometry.Scheme.Cover.LocallyDirected S.U := AlgebraicGeometry.Scheme.Cover.LocallyDirected.mk S.t.trans S.t.trans_id S.t.trans_comp S.t.w S.t.directed S.t.property_trans; t.trans S.f ≫ S.U.f S.y = S.U.f S.x
end DirectedCoverTransition
section RelativeGluingCartesian
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3499QData (C : Type) where
  F : C → AlgebraicGeometry.Scheme.{0}
  i : C
  U : AlgebraicGeometry.Scheme.OpenCover.{0} (F i)
  [j : Leanify.Types.SmallCategory U.I₀]
  [a : AlgebraicGeometry.Scheme.Cover.LocallyDirected U]
  t : AlgebraicGeometry.Scheme.Cover.RelativeGluingData U
abbrev JFNewCat3499QInputOf (C : Type) := JFNewCat3499QData C
open Classical in
noncomputable abbrev JFNewCat3499QLawOf {C : Type} (S : JFNewCat3499QInputOf C) : Prop := letI := S.j; letI := S.a; let t : AlgebraicGeometry.Scheme.Cover.RelativeGluingData S.U := AlgebraicGeometry.Scheme.Cover.RelativeGluingData.mk S.t.functor S.t.natTrans S.t.equifibered; t.natTrans.Equifibered
end RelativeGluingCartesian
section GluedColimitVertex
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3500QData (C : Type) where
  F : C → AlgebraicGeometry.Scheme.{0}
  i : C
  U : AlgebraicGeometry.Scheme.OpenCover.{0} (F i)
  [j : Leanify.Types.SmallCategory U.I₀]
  [a : AlgebraicGeometry.Scheme.Cover.LocallyDirected U]
  P : MorphismProperty AlgebraicGeometry.Scheme.{0}
  [b : P.IsStableUnderBaseChange]
  J : Type
  [d : Leanify.Types.SmallCategory J]
  D : J ⥤ P.Over ⊤ (F i)
  t : AlgebraicGeometry.Scheme.Cover.ColimitGluingData D U
  x : U.I₀
abbrev JFNewCat3500QInputOf (C : Type) := JFNewCat3500QData C
open Classical in
noncomputable abbrev JFNewCat3500QLawOf {C : Type} (S : JFNewCat3500QInputOf C) : Prop := letI := S.j; letI := S.a; letI := S.b; letI := S.d; let t : AlgebraicGeometry.Scheme.Cover.ColimitGluingData S.D S.U := AlgebraicGeometry.Scheme.Cover.ColimitGluingData.mk S.t.cocone S.t.isColimit S.t.prop_trans; (t.cocone S.x).pt = (S.t.cocone S.x).pt
end GluedColimitVertex
section RelativeCoverStructure
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3501QData (C : Type) where
  F : C → AlgebraicGeometry.Scheme.{0}
  i : C
  B : AlgebraicGeometry.Scheme.{0}
  [a : (F i).Over B]
  U : AlgebraicGeometry.Scheme.OpenCover.{0} (F i)
  t : AlgebraicGeometry.Scheme.Cover.Over B U
  x : U.I₀
abbrev JFNewCat3501QInputOf (C : Type) := JFNewCat3501QData C
open Classical in
noncomputable abbrev JFNewCat3501QLawOf {C : Type} (S : JFNewCat3501QInputOf C) : Prop := letI := S.a; let t : AlgebraicGeometry.Scheme.Cover.Over S.B S.U := AlgebraicGeometry.Scheme.Cover.Over.mk S.t.over S.t.isOver_map; letI := t.over S.x; (S.U.f S.x).IsOver S.B
end RelativeCoverStructure
section AffineComparisonCone
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3502QData (C : Type) [Leanify.Types.SmallCategory C] where
  B : AlgebraicGeometry.Scheme.{0}
  X : AlgebraicGeometry.Scheme.{0}
  D : C ⥤ AlgebraicGeometry.Scheme.{0}
  t : D ⟶ (Functor.const C).obj B
  f : X ⟶ B
  u : AlgebraicGeometry.ExistsHomHomCompEqCompAux D t f
abbrev JFNewCat3502QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3502QData C
open Classical in
noncomputable abbrev JFNewCat3502QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3502QInputOf C) : Prop := letI := S.u.h𝒰S; letI := S.u.h𝒰X; let a : AlgebraicGeometry.ExistsHomHomCompEqCompAux S.D S.t S.f := AlgebraicGeometry.ExistsHomHomCompEqCompAux.mk S.u.c S.u.hc S.u.i S.u.a S.u.ha S.u.b S.u.hb S.u.hab S.u.𝒰S S.u.𝒰X; a.c.π.app a.i ≫ a.a = a.c.π.app a.i ≫ a.b
end AffineComparisonCone
section OppositeCellRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3503QData (C : Type) where
  [b : Bicategory.{0,0} C]
  X : Cᵒᵖ
  Y : Cᵒᵖ
  f : X ⟶ Y
  g : X ⟶ Y
  u : f.unop ⟶ g.unop
abbrev JFNewCat3503QInputOf (C : Type) := JFNewCat3503QData C
open Classical in
noncomputable abbrev JFNewCat3503QLawOf {C : Type} (S : JFNewCat3503QInputOf C) : Prop := letI := S.b; let t : _root_.Bicategory.Opposite.Hom2 S.f S.g := _root_.Bicategory.Opposite.Hom2.op2' S.u; t.unop2 = S.u
end OppositeCellRecovery
section InducedCellRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3504QData (C : Type) where
  [b : Bicategory.{0,0} C]
  B : Type
  F : B → C
  X : CategoryTheory.Bicategory.InducedBicategory C F
  Y : CategoryTheory.Bicategory.InducedBicategory C F
  f : X ⟶ Y
  g : X ⟶ Y
  u : f.hom ⟶ g.hom
abbrev JFNewCat3504QInputOf (C : Type) := JFNewCat3504QData C
open Classical in
noncomputable abbrev JFNewCat3504QLawOf {C : Type} (S : JFNewCat3504QInputOf C) : Prop := letI := S.b; let t : CategoryTheory.Bicategory.InducedBicategory.Hom₂ S.f S.g := CategoryTheory.Bicategory.InducedBicategory.Hom₂.mk S.u; t.hom = S.u
end InducedCellRecovery
section EnrichedOrdinaryCell
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3505QData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : EnrichedOrdinaryCategory Cat.{0,0} C]
  X : CatEnrichedOrdinary C
  Y : CatEnrichedOrdinary C
  f : X ⟶ Y
  g : X ⟶ Y
  u : CatEnrichedOrdinary.homEquiv f ⟶ CatEnrichedOrdinary.homEquiv g
abbrev JFNewCat3505QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3505QData C
open Classical in
noncomputable abbrev JFNewCat3505QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3505QInputOf C) : Prop := letI := S.a; let t : CatEnrichedOrdinary.Hom S.f S.g := CatEnrichedOrdinary.Hom.mk' S.u; t.base' = S.u
end EnrichedOrdinaryCell
section PseudofunctorPropertyValue
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3506QData (C : Type) where
  [b : Bicategory.{0,0} C]
  F : Pseudofunctor C Cat.{0,0}
  P : ∀ X, ObjectProperty (F.obj X)
  X : C
  Y : F.obj X
abbrev JFNewCat3506QInputOf (C : Type) := JFNewCat3506QData C
open Classical in
noncomputable abbrev JFNewCat3506QLawOf {C : Type} (S : JFNewCat3506QInputOf C) : Prop := letI := S.b; let t : S.F.ObjectProperty := Pseudofunctor.ObjectProperty.mk S.P; t.prop S.X S.Y ↔ S.P S.X S.Y
end PseudofunctorPropertyValue
section BicategoryUnitorInverse
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3507QData (C : Type) where
  [b : Bicategory.{0,0} C]
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFNewCat3507QInputOf (C : Type) := JFNewCat3507QData C
open Classical in
noncomputable abbrev JFNewCat3507QLawOf {C : Type} (S : JFNewCat3507QInputOf C) : Prop := letI := S.b; let t : Bicategory.{0,0} C := Bicategory.mk S.b.homCategory S.b.whiskerLeft S.b.whiskerRight S.b.associator S.b.leftUnitor S.b.rightUnitor S.b.whiskerLeft_id S.b.whiskerLeft_comp S.b.id_whiskerLeft S.b.comp_whiskerLeft S.b.id_whiskerRight S.b.comp_whiskerRight S.b.whiskerRight_id S.b.whiskerRight_comp S.b.whisker_assoc S.b.whisker_exchange S.b.pentagon S.b.triangle; let e := t.leftUnitor S.f; e.hom ≫ e.inv = 𝟙 _
end BicategoryUnitorInverse

section
structure JBCellularSubsetOf (E : Type) [TopologicalSpace E] where
  s : Set E
  t : Set E
  d : Topology.RelCWComplex s t
  x : E
  hx : x ∈ t
  a : @Topology.RelCWComplex.Subcomplex E _ s t d
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBCellularSubsetPointOf (z : JBCellularSubsetOf E) : E :=
  z.x
noncomputable abbrev JBCellularSubsetTest0Of (z : JBCellularSubsetOf E) : Prop :=
  letI := z.d; IsClosed (@Topology.RelCWComplex.Subcomplex.mk E _ z.s z.t (Topology.RelCWComplex.mk (C := z.s) (D := z.t) (@Topology.RelCWComplex.cell E _ z.s z.t z.d) (@Topology.RelCWComplex.map E _ z.s z.t z.d) (@Topology.RelCWComplex.source_eq E _ z.s z.t z.d) (@Topology.RelCWComplex.continuousOn E _ z.s z.t z.d) (@Topology.RelCWComplex.continuousOn_symm E _ z.s z.t z.d) (@Topology.RelCWComplex.pairwiseDisjoint' E _ z.s z.t z.d) (@Topology.RelCWComplex.disjointBase' E _ z.s z.t z.d) (@Topology.RelCWComplex.mapsTo E _ z.s z.t z.d) (@Topology.RelCWComplex.closed' E _ z.s z.t z.d) (@Topology.RelCWComplex.isClosedBase E _ z.s z.t z.d) (@Topology.RelCWComplex.union' E _ z.s z.t z.d)) z.a.carrier z.a.I z.a.closed' z.a.union').carrier
noncomputable abbrev JBCellularSubsetTest1Of (z : JBCellularSubsetOf E) : Prop :=
  letI := z.d; z.x ∈ (@Topology.RelCWComplex.Subcomplex.mk E _ z.s z.t (Topology.RelCWComplex.mk (C := z.s) (D := z.t) (@Topology.RelCWComplex.cell E _ z.s z.t z.d) (@Topology.RelCWComplex.map E _ z.s z.t z.d) (@Topology.RelCWComplex.source_eq E _ z.s z.t z.d) (@Topology.RelCWComplex.continuousOn E _ z.s z.t z.d) (@Topology.RelCWComplex.continuousOn_symm E _ z.s z.t z.d) (@Topology.RelCWComplex.pairwiseDisjoint' E _ z.s z.t z.d) (@Topology.RelCWComplex.disjointBase' E _ z.s z.t z.d) (@Topology.RelCWComplex.mapsTo E _ z.s z.t z.d) (@Topology.RelCWComplex.closed' E _ z.s z.t z.d) (@Topology.RelCWComplex.isClosedBase E _ z.s z.t z.d) (@Topology.RelCWComplex.union' E _ z.s z.t z.d)) z.a.carrier z.a.I z.a.closed' z.a.union').carrier
end
section
structure JBAffineMixtureOf (E : Type) [TopologicalSpace E] where
  p : Convexity.ConvexSpace ℝ E
  f : @Convexity.ConvexSpace.AffineMap ℝ _ _ _ E E p p
  x : E
  s : Convexity.StdSimplex ℝ E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBAffineMixtureFirstOf (z : JBAffineMixtureOf E) : E :=
  letI := z.p; (@Convexity.ConvexSpace.AffineMap.mk ℝ _ _ _ E E (Convexity.ConvexSpace.mk' (@Convexity.ConvexSpace.sConvexComb ℝ E _ _ _ z.p) (@Convexity.ConvexSpace.sConvexComb_single ℝ E _ _ _ z.p) (@Convexity.ConvexSpace.assoc ℝ E _ _ _ z.p)) (Convexity.ConvexSpace.mk' (@Convexity.ConvexSpace.sConvexComb ℝ E _ _ _ z.p) (@Convexity.ConvexSpace.sConvexComb_single ℝ E _ _ _ z.p) (@Convexity.ConvexSpace.assoc ℝ E _ _ _ z.p)) z.f.toFun z.f.isAffineMap_toFun).toFun z.x
noncomputable abbrev JBAffineMixtureSecondOf (z : JBAffineMixtureOf E) : E :=
  letI := z.p; z.f.toFun z.x
noncomputable abbrev JBAffineMixtureTest0Of (z : JBAffineMixtureOf E) : Prop :=
  letI := z.p; (@Convexity.ConvexSpace.AffineMap.mk ℝ _ _ _ E E (Convexity.ConvexSpace.mk' (@Convexity.ConvexSpace.sConvexComb ℝ E _ _ _ z.p) (@Convexity.ConvexSpace.sConvexComb_single ℝ E _ _ _ z.p) (@Convexity.ConvexSpace.assoc ℝ E _ _ _ z.p)) (Convexity.ConvexSpace.mk' (@Convexity.ConvexSpace.sConvexComb ℝ E _ _ _ z.p) (@Convexity.ConvexSpace.sConvexComb_single ℝ E _ _ _ z.p) (@Convexity.ConvexSpace.assoc ℝ E _ _ _ z.p)) z.f.toFun z.f.isAffineMap_toFun).toFun (Convexity.sConvexComb z.s) = Convexity.sConvexComb (z.s.map z.f.toFun)
end
section
structure JBRationalValuationOf (E : Type) [TopologicalSpace E] where
  v : Valued ℚ NNReal
  a : ℚ
  b : ℚ
  g : ContinuousMap NNReal E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBRationalValuationFirstOf (z : JBRationalValuationOf E) : E :=
  z.g (@Valued.v ℚ _ NNReal _ (@Valued.mk ℚ _ NNReal _ z.v.toUniformSpace z.v.toIsUniformAddGroup (@Valued.v ℚ _ NNReal _ z.v) (@Valued.is_topological_valuation ℚ _ NNReal _ z.v)) z.a)
noncomputable abbrev JBRationalValuationSecondOf (z : JBRationalValuationOf E) : E :=
  z.g (@Valued.v ℚ _ NNReal _ z.v z.a)
noncomputable abbrev JBRationalValuationTest0Of (z : JBRationalValuationOf E) : Prop :=
  @Valued.v ℚ _ NNReal _ (@Valued.mk ℚ _ NNReal _ z.v.toUniformSpace z.v.toIsUniformAddGroup (@Valued.v ℚ _ NNReal _ z.v) (@Valued.is_topological_valuation ℚ _ NNReal _ z.v)) (z.a * z.b) = @Valued.v ℚ _ NNReal _ (@Valued.mk ℚ _ NNReal _ z.v.toUniformSpace z.v.toIsUniformAddGroup (@Valued.v ℚ _ NNReal _ z.v) (@Valued.is_topological_valuation ℚ _ NNReal _ z.v)) z.a * @Valued.v ℚ _ NNReal _ (@Valued.mk ℚ _ NNReal _ z.v.toUniformSpace z.v.toIsUniformAddGroup (@Valued.v ℚ _ NNReal _ z.v) (@Valued.is_topological_valuation ℚ _ NNReal _ z.v)) z.b
end
section
structure JBTaggedBoxLimitOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : BoxIntegral.Box (Fin 1)
  f : (Fin 1 → ℝ) → E
  v : BoxIntegral.BoxAdditiveMap (Fin 1) (E →L[ℝ] E) ⊤
  x : E
  h : BoxIntegral.HasIntegral I (BoxIntegral.IntegrationParams.mk true true false) f v x
  k : BoxIntegral.HasIntegral I (BoxIntegral.IntegrationParams.mk false false false) f v x
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBTaggedBoxLimitPointOf (z : JBTaggedBoxLimitOf E) : E :=
  z.x
noncomputable abbrev JBTaggedBoxLimitTest0Of (z : JBTaggedBoxLimitOf E) : Prop :=
  BoxIntegral.HasIntegral z.I (BoxIntegral.IntegrationParams.mk false true false) z.f z.v z.x
noncomputable abbrev JBTaggedBoxLimitTest1Of (z : JBTaggedBoxLimitOf E) : Prop :=
  ∀ y, BoxIntegral.HasIntegral z.I (BoxIntegral.IntegrationParams.mk false false false) z.f z.v y → BoxIntegral.HasIntegral z.I (BoxIntegral.IntegrationParams.mk false true false) z.f z.v y
end
section
open scoped ComplexOrder
structure JBAmplifiedPositiveOf (E : Type) [TopologicalSpace E] where
  f : CompletelyPositiveMap ℂ ℂ
  a : ℂ
  n : ℕ
  M : CStarMatrix (Fin n) (Fin n) ℂ
  h : 0 ≤ M
  g : ContinuousMap ℂ E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBAmplifiedPositiveFirstOf (z : JBAmplifiedPositiveOf E) : E :=
  z.g ((CompletelyPositiveMap.mk z.f.toLinearMap z.f.map_cstarMatrix_nonneg').toLinearMap z.a)
noncomputable abbrev JBAmplifiedPositiveSecondOf (z : JBAmplifiedPositiveOf E) : E :=
  z.g (z.f.toLinearMap z.a)
noncomputable abbrev JBAmplifiedPositiveTest0Of (z : JBAmplifiedPositiveOf E) : Prop :=
  0 ≤ z.M.map (CompletelyPositiveMap.mk z.f.toLinearMap z.f.map_cstarMatrix_nonneg').toLinearMap
end
section
open scoped ComplexOrder
structure JBModuleInnerValueOf (E : Type) [TopologicalSpace E] where
  p : CStarModule ℂ ℂ
  x : E
  g : ContinuousMap E ℂ
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBModuleInnerValuePointOf (z : JBModuleInnerValueOf E) : E :=
  z.x
noncomputable abbrev JBModuleInnerValueTest0Of (z : JBModuleInnerValueOf E) : Prop :=
  0 ≤ @Inner.inner ℂ ℂ (@CStarModule.toInner ℂ ℂ _ _ _ _ _ _ _ _ _ (@CStarModule.mk ℂ ℂ _ _ _ _ _ _ _ _ _ (@CStarModule.toInner ℂ ℂ _ _ _ _ _ _ _ _ _ z.p) (@CStarModule.inner_add_right ℂ ℂ _ _ _ _ _ _ _ _ _ z.p) (@CStarModule.inner_self_nonneg ℂ ℂ _ _ _ _ _ _ _ _ _ z.p) (@CStarModule.inner_self ℂ ℂ _ _ _ _ _ _ _ _ _ z.p) (@CStarModule.inner_op_smul_right ℂ ℂ _ _ _ _ _ _ _ _ _ z.p) (@CStarModule.inner_smul_right_complex ℂ ℂ _ _ _ _ _ _ _ _ _ z.p) (@CStarModule.star_inner ℂ ℂ _ _ _ _ _ _ _ _ _ z.p) (@CStarModule.norm_eq_sqrt_norm_inner_self ℂ ℂ _ _ _ _ _ _ _ _ _ z.p))) (z.g z.x) (z.g z.x)
noncomputable abbrev JBModuleInnerValueTest1Of (z : JBModuleInnerValueOf E) : Prop :=
  ‖z.g z.x‖ = Real.sqrt ‖@Inner.inner ℂ ℂ (@CStarModule.toInner ℂ ℂ _ _ _ _ _ _ _ _ _ (@CStarModule.mk ℂ ℂ _ _ _ _ _ _ _ _ _ (@CStarModule.toInner ℂ ℂ _ _ _ _ _ _ _ _ _ z.p) (@CStarModule.inner_add_right ℂ ℂ _ _ _ _ _ _ _ _ _ z.p) (@CStarModule.inner_self_nonneg ℂ ℂ _ _ _ _ _ _ _ _ _ z.p) (@CStarModule.inner_self ℂ ℂ _ _ _ _ _ _ _ _ _ z.p) (@CStarModule.inner_op_smul_right ℂ ℂ _ _ _ _ _ _ _ _ _ z.p) (@CStarModule.inner_smul_right_complex ℂ ℂ _ _ _ _ _ _ _ _ _ z.p) (@CStarModule.star_inner ℂ ℂ _ _ _ _ _ _ _ _ _ z.p) (@CStarModule.norm_eq_sqrt_norm_inner_self ℂ ℂ _ _ _ _ _ _ _ _ _ z.p))) (z.g z.x) (z.g z.x)‖
end
section
structure JBInvariantDifferentiationOf (E : Type) [TopologicalSpace E] where
  d : LeftInvariantDerivation (modelWithCornersSelf ℝ ℝ) ℝ
  f : ContMDiffMap (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ ℝ) ℝ ℝ (↑(⊤ : ENat))
  g : ContMDiffMap (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ ℝ) ℝ ℝ (↑(⊤ : ENat))
  a : ℝ
  u : ContinuousMap ℝ E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBInvariantDifferentiationFirstOf (z : JBInvariantDifferentiationOf E) : E :=
  z.u ((LeftInvariantDerivation.mk (I := (modelWithCornersSelf ℝ ℝ)) (G := ℝ) z.d.toDerivation z.d.left_invariant'').toDerivation z.f z.a)
noncomputable abbrev JBInvariantDifferentiationSecondOf (z : JBInvariantDifferentiationOf E) : E :=
  z.u (z.d.toDerivation z.f z.a)
noncomputable abbrev JBInvariantDifferentiationTest0Of (z : JBInvariantDifferentiationOf E) : Prop :=
  (LeftInvariantDerivation.mk (I := (modelWithCornersSelf ℝ ℝ)) (G := ℝ) z.d.toDerivation z.d.left_invariant'').toDerivation (z.f + z.g) = z.d.toDerivation z.f + z.d.toDerivation z.g
end
section
structure JBComplexReconstructionOf (E : Type) [TopologicalSpace E] where
  a : ℂ
  g : ContinuousMap ℝ E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBComplexReconstructionFirstOf (z : JBComplexReconstructionOf E) : E :=
  z.g (@RCLike.re ℂ (@RCLike.mk ℂ _ _ _ _ (@RCLike.re ℂ inferInstance) (@RCLike.im ℂ inferInstance) (@RCLike.I ℂ inferInstance) (@RCLike.I_re_ax ℂ inferInstance) (@RCLike.I_mul_I_ax ℂ inferInstance) (@RCLike.re_add_im_ax ℂ inferInstance) (@RCLike.ofReal_re_ax ℂ inferInstance) (@RCLike.ofReal_im_ax ℂ inferInstance) (@RCLike.mul_re_ax ℂ inferInstance) (@RCLike.mul_im_ax ℂ inferInstance) (@RCLike.conj_re_ax ℂ inferInstance) (@RCLike.conj_im_ax ℂ inferInstance) (@RCLike.conj_I_ax ℂ inferInstance) (@RCLike.norm_sq_eq_def_ax ℂ inferInstance) (@RCLike.mul_im_I_ax ℂ inferInstance) (@RCLike.toPartialOrder ℂ inferInstance) (@RCLike.le_iff_re_im ℂ inferInstance) _) z.a)
noncomputable abbrev JBComplexReconstructionSecondOf (z : JBComplexReconstructionOf E) : E :=
  z.g z.a.re
noncomputable abbrev JBComplexReconstructionTest0Of (z : JBComplexReconstructionOf E) : Prop :=
  @RCLike.re ℂ (@RCLike.mk ℂ _ _ _ _ (@RCLike.re ℂ inferInstance) (@RCLike.im ℂ inferInstance) (@RCLike.I ℂ inferInstance) (@RCLike.I_re_ax ℂ inferInstance) (@RCLike.I_mul_I_ax ℂ inferInstance) (@RCLike.re_add_im_ax ℂ inferInstance) (@RCLike.ofReal_re_ax ℂ inferInstance) (@RCLike.ofReal_im_ax ℂ inferInstance) (@RCLike.mul_re_ax ℂ inferInstance) (@RCLike.mul_im_ax ℂ inferInstance) (@RCLike.conj_re_ax ℂ inferInstance) (@RCLike.conj_im_ax ℂ inferInstance) (@RCLike.conj_I_ax ℂ inferInstance) (@RCLike.norm_sq_eq_def_ax ℂ inferInstance) (@RCLike.mul_im_I_ax ℂ inferInstance) (@RCLike.toPartialOrder ℂ inferInstance) (@RCLike.le_iff_re_im ℂ inferInstance) _) (starRingEnd ℂ z.a) = z.a.re
end
section
structure JBLogarithmicBallOf (E : Type) [MetricSpace E] where
  s : Finset E
  x : E
  hx : x ∈ s
  a : ENNReal
  ha : 1 < a
  c : ENNReal
variable {E : Type} [MetricSpace E]
noncomputable abbrev JBLogarithmicBallFirstOf (z : JBLogarithmicBallOf E) : E :=
  (PairReduction.logSizeBallStruct.mk z.s z.x (PairReduction.logSizeRadius z.x z.s z.a z.c)).point
noncomputable abbrev JBLogarithmicBallSecondOf (z : JBLogarithmicBallOf E) : E :=
  z.x
noncomputable abbrev JBLogarithmicBallTest0Of (z : JBLogarithmicBallOf E) : Prop :=
  z.a ^ ((PairReduction.logSizeBallStruct.mk z.s z.x (PairReduction.logSizeRadius z.x z.s z.a z.c)).radius - 1) ≤ (((PairReduction.logSizeBallStruct.mk z.s z.x (PairReduction.logSizeRadius z.x z.s z.a z.c)).smallBall z.c).card : ENNReal)
end
section
structure JBTangentChartLiftOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : ModelWithCorners ℝ E E
  x : E
  y : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBTangentChartLiftFirstOf (z : JBTangentChartLiftOf E) : E :=
  (ModelWithCorners.tangent z.I (show ModelProd E E from (z.x,z.y))).2
noncomputable abbrev JBTangentChartLiftSecondOf (z : JBTangentChartLiftOf E) : E :=
  z.y
noncomputable abbrev JBTangentChartLiftTest0Of (z : JBTangentChartLiftOf E) : Prop :=
  (ModelWithCorners.tangent z.I).symm (ModelWithCorners.tangent z.I (show ModelProd E E from (z.x,z.y))) = (show ModelProd E E from (z.x,z.y))
end
section
structure JBExponentialCoefficientsOf (E : Type) [TopologicalSpace E] where
  x : E
  f : ContinuousMap E ℝ
  n : ℕ
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBExponentialCoefficientsPointOf (z : JBExponentialCoefficientsOf E) : E :=
  z.x
noncomputable abbrev JBExponentialCoefficientsTest0Of (z : JBExponentialCoefficientsOf E) : Prop :=
  NormedSpace.expSeries ℝ ℝ z.n = FormalMultilinearSeries.ofScalars ℝ (fun n => (n.factorial : ℝ)⁻¹) z.n
noncomputable abbrev JBExponentialCoefficientsTest1Of (z : JBExponentialCoefficientsOf E) : Prop :=
  NormedSpace.expSeries ℝ ℝ z.n (fun _ => z.f z.x) = (z.n.factorial : ℝ)⁻¹ • (z.f z.x)^z.n
end
section
structure JBSquareIndicatorOf (E : Type) [MeasurableSpace E] where
  μ : MeasureTheory.Measure E
  s : Set E
  hs : MeasurableSet s
  hμ : μ s ≠ ⊤
  x : E
  hx : x ∈ s
  a : ℝ
  b : ℝ
variable {E : Type} [MeasurableSpace E]
noncomputable abbrev JBSquareIndicatorPointOf (z : JBSquareIndicatorOf E) : E :=
  z.x
noncomputable abbrev JBSquareIndicatorTest0Of (z : JBSquareIndicatorOf E) : Prop :=
  MeasureTheory.indicatorConstLp 2 z.hs z.hμ z.a + MeasureTheory.indicatorConstLp 2 z.hs z.hμ z.b = MeasureTheory.indicatorConstLp 2 z.hs z.hμ (z.a + z.b)
noncomputable abbrev JBSquareIndicatorTest1Of (z : JBSquareIndicatorOf E) : Prop :=
  MeasureTheory.indicatorConstLp 2 z.hs z.hμ z.a - MeasureTheory.indicatorConstLp 2 z.hs z.hμ z.b = MeasureTheory.indicatorConstLp 2 z.hs z.hμ (z.a - z.b)
end
section
structure JBPulledSeminormOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  p : Seminorm ℝ E
  f : E →ₗ[ℝ] E
  x : E
  a : ℝ
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBPulledSeminormPointOf (z : JBPulledSeminormOf E) : E :=
  z.x
noncomputable abbrev JBPulledSeminormTest0Of (z : JBPulledSeminormOf E) : Prop :=
  (Seminorm.comp z.p z.f) (z.a • z.x) = ‖z.a‖ * (Seminorm.comp z.p z.f) z.x
noncomputable abbrev JBPulledSeminormTest1Of (z : JBPulledSeminormOf E) : Prop :=
  (Seminorm.comp z.p z.f) (z.x + z.f z.x) ≤ (Seminorm.comp z.p z.f) z.x + (Seminorm.comp z.p z.f) (z.f z.x)
end
section EnrichedHomUnitEvaluation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3508QData (C : Type) [Leanify.Types.SmallCategory C] where
  V : Type
  [v : Leanify.Types.SmallCategory V]
  [m : MonoidalCategory V]
  [t : EnrichedOrdinaryCategory V C]
  X : C
abbrev JFNewCat3508QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3508QData C
open Classical in
noncomputable abbrev JFNewCat3508QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3508QInputOf C) : Prop := letI := S.v; letI := S.m; letI := S.t; let u : EnrichedOrdinaryCategory S.V C := EnrichedOrdinaryCategory.mk S.t.homEquiv S.t.homEquiv_id S.t.homEquiv_comp; u.homEquiv (𝟙 S.X) = eId S.V S.X
end EnrichedHomUnitEvaluation
section GradedTransformationComponent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3509QData (C : Type) where
  V : Type
  [v : Leanify.Types.SmallCategory V]
  [m : MonoidalCategory V]
  [c : EnrichedCategory V C]
  D : Type
  [d : EnrichedCategory V D]
  A : Center V
  F : EnrichedFunctor V C D
  G : EnrichedFunctor V C D
  t : GradedNatTrans A F G
  X : C
abbrev JFNewCat3509QInputOf (C : Type) := JFNewCat3509QData C
open Classical in
noncomputable abbrev JFNewCat3509QLawOf {C : Type} (S : JFNewCat3509QInputOf C) : Prop := letI := S.v; letI := S.m; letI := S.c; letI := S.d; let u : GradedNatTrans S.A S.F S.G := GradedNatTrans.mk S.t.app S.t.naturality; u.app S.X = S.t.app S.X
end GradedTransformationComponent
section DescentOverlapMap
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3510QData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  I : Type
  B : C
  X : I → C
  f : ∀ i, X i ⟶ B
  p : ∀ i j, ChosenPullback (f i) (f j)
  q : ∀ i j k, ChosenPullback₃ (p i j) (p j k) (p i k)
  i : I
  t : F.DescentData' p q
  j : I
abbrev JFNewCat3510QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3510QData C
open Classical in
noncomputable abbrev JFNewCat3510QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3510QInputOf C) : Prop := let u : S.F.DescentData' S.p S.q := Pseudofunctor.DescentData'.mk S.t.obj S.t.hom S.t.pullHom'_hom_self S.t.pullHom'_hom_comp; u.hom S.i S.j = S.t.hom S.i S.j
end DescentOverlapMap
section DescentMorphismValue
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3511QData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  I : Type
  B : C
  X : I → C
  f : ∀ i, X i ⟶ B
  p : ∀ i j, ChosenPullback (f i) (f j)
  q : ∀ i j k, ChosenPullback₃ (p i j) (p j k) (p i k)
  i : I
  A : F.DescentData' p q
  D : F.DescentData' p q
  t : Pseudofunctor.DescentData'.Hom A D
abbrev JFNewCat3511QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3511QData C
open Classical in
noncomputable abbrev JFNewCat3511QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3511QInputOf C) : Prop := let u : Pseudofunctor.DescentData'.Hom S.A S.D := Pseudofunctor.DescentData'.Hom.mk S.t.hom S.t.comm; u.hom S.i = S.t.hom S.i
end DescentMorphismValue
section ConcreteArrowRoundTrip
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3512QData (C : Type) [Leanify.Types.SmallCategory C] where
  FC : C → C → Type
  CC : C → Type
  [a : ∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  t : ConcreteCategory C FC (CC := CC)
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFNewCat3512QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3512QData C
open Classical in
noncomputable abbrev JFNewCat3512QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3512QInputOf C) : Prop := letI := S.a; let t : ConcreteCategory C S.FC (CC := S.CC) := ConcreteCategory.mk S.t.hom S.t.ofHom S.t.hom_ofHom S.t.ofHom_hom S.t.id_apply S.t.comp_apply; t.ofHom (t.hom S.f) = S.f
end ConcreteArrowRoundTrip
section LinearArrowBalance
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3513QData (C : Type) [Leanify.Types.SmallCategory C] where
  R : Type
  [r : Semiring R]
  [a : Preadditive C]
  t : Linear R C
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
  x : R
abbrev JFNewCat3513QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3513QData C
open Classical in
noncomputable abbrev JFNewCat3513QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3513QInputOf C) : Prop := letI := S.r; letI := S.a; letI : Linear S.R C := Linear.mk S.t.homModule S.t.smul_comp S.t.comp_smul; (S.x • S.f) ≫ S.g = S.f ≫ (S.x • S.g)
end LinearArrowBalance
section AbelianZeroComposition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3514QData (C : Type) [Leanify.Types.SmallCategory C] where
  t : NonPreadditiveAbelian C
  X : C
  Y : C
  Z : C
  g : Y ⟶ Z
abbrev JFNewCat3514QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3514QData C
open Classical in
noncomputable abbrev JFNewCat3514QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3514QInputOf C) : Prop := letI : NonPreadditiveAbelian C := @NonPreadditiveAbelian.mk C _ S.t.toHasZeroMorphisms S.t.toIsNormalMonoCategory S.t.toIsNormalEpiCategory S.t.has_zero_object S.t.has_kernels S.t.has_cokernels S.t.has_finite_products S.t.has_finite_coproducts; (0 : S.X ⟶ S.Y) ≫ S.g = 0
end AbelianZeroComposition
section BifunctorShiftComparison
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3515QData (C : Type) [Leanify.Types.SmallCategory C] where
  M : Type
  [a : AddCommMonoid M]
  [s : HasShift C M]
  G : C ⥤ C ⥤ C
  h : CommShift₂Setup C M
  t : G.CommShift₂ h
  X : C
  m : M
abbrev JFNewCat3515QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3515QData C
open Classical in
noncomputable abbrev JFNewCat3515QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3515QInputOf C) : Prop := letI := S.a; letI := S.s; let t : S.G.CommShift₂ S.h := Functor.CommShift₂.mk S.t.commShiftObj S.t.commShift_map S.t.commShiftFlipObj S.t.commShift_flip_map (@Functor.CommShift₂.comm C C C _ _ _ S.M S.a S.s S.s S.s S.G S.h S.t); letI := t.commShiftObj S.X; let e := Functor.commShiftIso (S.G.obj S.X) S.m; e.hom ≫ e.inv = 𝟙 _
end BifunctorShiftComparison
section InducedDayEmbeddingValue
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3516QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  V : Type
  [v : Leanify.Types.SmallCategory V]
  [n : MonoidalCategory V]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  t : MonoidalCategory.InducedLawfulDayConvolutionMonoidalCategoryStructCore C V D
  X : D
  Y : C
abbrev JFNewCat3516QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3516QData C
open Classical in
noncomputable abbrev JFNewCat3516QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3516QInputOf C) : Prop := letI := S.m; letI := S.v; letI := S.n; letI := S.d; let t : MonoidalCategory.InducedLawfulDayConvolutionMonoidalCategoryStructCore C S.V S.D := MonoidalCategory.InducedLawfulDayConvolutionMonoidalCategoryStructCore.mk (@MonoidalCategory.InducedLawfulDayConvolutionMonoidalCategoryStructCore.ι C _ S.V _ S.m S.n S.D _ S.t) (@MonoidalCategory.InducedLawfulDayConvolutionMonoidalCategoryStructCore.fullyFaithulι C _ S.V _ S.m S.n S.D _ S.t) (@MonoidalCategory.InducedLawfulDayConvolutionMonoidalCategoryStructCore.tensorObj C _ S.V _ S.m S.n S.D _ S.t) (@MonoidalCategory.InducedLawfulDayConvolutionMonoidalCategoryStructCore.convolutions' C _ S.V _ S.m S.n S.D _ S.t) (@MonoidalCategory.InducedLawfulDayConvolutionMonoidalCategoryStructCore.tensorObjIsoConvolution C _ S.V _ S.m S.n S.D _ S.t) (@MonoidalCategory.InducedLawfulDayConvolutionMonoidalCategoryStructCore.convolutionUnitApp C _ S.V _ S.m S.n S.D _ S.t) (@MonoidalCategory.InducedLawfulDayConvolutionMonoidalCategoryStructCore.convolutionUnitApp_eq C _ S.V _ S.m S.n S.D _ S.t) (@MonoidalCategory.InducedLawfulDayConvolutionMonoidalCategoryStructCore.tensorHom C _ S.V _ S.m S.n S.D _ S.t) (@MonoidalCategory.InducedLawfulDayConvolutionMonoidalCategoryStructCore.tensorHom_eq C _ S.V _ S.m S.n S.D _ S.t) (@MonoidalCategory.InducedLawfulDayConvolutionMonoidalCategoryStructCore.tensorUnit C _ S.V _ S.m S.n S.D _ S.t) (@MonoidalCategory.InducedLawfulDayConvolutionMonoidalCategoryStructCore.tensorUnitConvolutionUnit C _ S.V _ S.m S.n S.D _ S.t); ((@MonoidalCategory.InducedLawfulDayConvolutionMonoidalCategoryStructCore.ι C _ S.V _ S.m S.n S.D _ t).obj S.X).obj S.Y = ((@MonoidalCategory.InducedLawfulDayConvolutionMonoidalCategoryStructCore.ι C _ S.V _ S.m S.n S.D _ S.t).obj S.X).obj S.Y
end InducedDayEmbeddingValue
section CoherentDayEmbeddingValue
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3517QData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  V : Type
  [v : Leanify.Types.SmallCategory V]
  [n : MonoidalCategory V]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [s : MonoidalCategoryStruct D]
  t : MonoidalCategory.LawfulDayConvolutionMonoidalCategoryStruct C V D
  X : D
  Y : C
abbrev JFNewCat3517QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3517QData C
open Classical in
noncomputable abbrev JFNewCat3517QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3517QInputOf C) : Prop := letI := S.m; letI := S.v; letI := S.n; letI := S.d; letI := S.s; let t : MonoidalCategory.LawfulDayConvolutionMonoidalCategoryStruct C S.V S.D := MonoidalCategory.LawfulDayConvolutionMonoidalCategoryStruct.mk (@MonoidalCategory.LawfulDayConvolutionMonoidalCategoryStruct.ι C _ S.V _ S.m S.n S.D _ S.s S.t) (@MonoidalCategory.LawfulDayConvolutionMonoidalCategoryStruct.convolutionExtensionUnit C _ S.V _ S.m S.n S.D _ S.s S.t) (@MonoidalCategory.LawfulDayConvolutionMonoidalCategoryStruct.isPointwiseLeftKanExtensionConvolutionExtensionUnit C _ S.V _ S.m S.n S.D _ S.s S.t) (@MonoidalCategory.LawfulDayConvolutionMonoidalCategoryStruct.unitUnit C _ S.V _ S.m S.n S.D _ S.s S.t) (@MonoidalCategory.LawfulDayConvolutionMonoidalCategoryStruct.isPointwiseLeftKanExtensionUnitUnit C _ S.V _ S.m S.n S.D _ S.s S.t) (@MonoidalCategory.LawfulDayConvolutionMonoidalCategoryStruct.faithful_ι C _ S.V _ S.m S.n S.D _ S.s S.t) (@MonoidalCategory.LawfulDayConvolutionMonoidalCategoryStruct.convolutionExtensionUnit_comp_ι_map_tensorHom_app C _ S.V _ S.m S.n S.D _ S.s S.t) (@MonoidalCategory.LawfulDayConvolutionMonoidalCategoryStruct.convolutionExtensionUnit_comp_ι_map_whiskerLeft_app C _ S.V _ S.m S.n S.D _ S.s S.t) (@MonoidalCategory.LawfulDayConvolutionMonoidalCategoryStruct.convolutionExtensionUnit_comp_ι_map_whiskerRight_app C _ S.V _ S.m S.n S.D _ S.s S.t) (@MonoidalCategory.LawfulDayConvolutionMonoidalCategoryStruct.associator_hom_unit_unit C _ S.V _ S.m S.n S.D _ S.s S.t) (@MonoidalCategory.LawfulDayConvolutionMonoidalCategoryStruct.leftUnitor_hom_unit_app C _ S.V _ S.m S.n S.D _ S.s S.t) (@MonoidalCategory.LawfulDayConvolutionMonoidalCategoryStruct.rightUnitor_hom_unit_app C _ S.V _ S.m S.n S.D _ S.s S.t); ((@MonoidalCategory.LawfulDayConvolutionMonoidalCategoryStruct.ι C _ S.V _ S.m S.n S.D _ S.s t).obj S.X).obj S.Y = ((@MonoidalCategory.LawfulDayConvolutionMonoidalCategoryStruct.ι C _ S.V _ S.m S.n S.D _ S.s S.t).obj S.X).obj S.Y
end CoherentDayEmbeddingValue
section DistinguishedOctahedralFace
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3518QData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Preadditive C]
  [z : HasZeroObject C]
  [s : HasShift C ℤ]
  [b : ∀ n : ℤ, (shiftFunctor C n).Additive]
  [p : Pretriangulated C]
  X₁ : C
  X₂ : C
  X₃ : C
  Z₁₂ : C
  Z₁₃ : C
  Z₂₃ : C
  u₁₂ : X₁ ⟶ X₂
  u₂₃ : X₂ ⟶ X₃
  u₁₃ : X₁ ⟶ X₃
  h : u₁₂ ≫ u₂₃ = u₁₃
  v₁₂ : X₂ ⟶ Z₁₂
  w₁₂ : Z₁₂ ⟶ (shiftFunctor C (1 : ℤ)).obj X₁
  h₁₂ : Pretriangulated.Triangle.mk u₁₂ v₁₂ w₁₂ ∈ Pretriangulated.distinguishedTriangles
  v₂₃ : X₃ ⟶ Z₂₃
  w₂₃ : Z₂₃ ⟶ (shiftFunctor C (1 : ℤ)).obj X₂
  h₂₃ : Pretriangulated.Triangle.mk u₂₃ v₂₃ w₂₃ ∈ Pretriangulated.distinguishedTriangles
  v₁₃ : X₃ ⟶ Z₁₃
  w₁₃ : Z₁₃ ⟶ (shiftFunctor C (1 : ℤ)).obj X₁
  h₁₃ : Pretriangulated.Triangle.mk u₁₃ v₁₃ w₁₃ ∈ Pretriangulated.distinguishedTriangles
  t : Triangulated.Octahedron h h₁₂ h₂₃ h₁₃
abbrev JFNewCat3518QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3518QData C
open Classical in
noncomputable abbrev JFNewCat3518QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3518QInputOf C) : Prop := letI := S.a; letI := S.z; letI := S.s; letI := S.b; letI := S.p; let u : Triangulated.Octahedron S.h S.h₁₂ S.h₂₃ S.h₁₃ := Triangulated.Octahedron.mk S.t.m₁ S.t.m₃ S.t.comm₁ S.t.comm₂ S.t.comm₃ S.t.comm₄ S.t.mem; S.v₁₂ ≫ u.m₁ = S.u₂₃ ≫ S.v₁₃
end DistinguishedOctahedralFace
section RotatedOctahedralFace
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3519QData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Preadditive C]
  [z : HasZeroObject C]
  [s : HasShift C ℤ]
  [b : ∀ n : ℤ, (shiftFunctor C n).Additive]
  [p : Pretriangulated C]
  X₁ : C
  X₂ : C
  X₃ : C
  Z₁₂ : C
  Z₁₃ : C
  Z₂₃ : C
  u₁₂ : X₁ ⟶ X₂
  u₂₃ : X₂ ⟶ X₃
  u₁₃ : X₁ ⟶ X₃
  h : u₁₂ ≫ u₂₃ = u₁₃
  v₁₂ : Z₁₂ ⟶ X₁
  w₁₂ : X₂ ⟶ (shiftFunctor C (1 : ℤ)).obj Z₁₂
  h₁₂ : Pretriangulated.Triangle.mk v₁₂ u₁₂ w₁₂ ∈ Pretriangulated.distinguishedTriangles
  v₂₃ : Z₂₃ ⟶ X₂
  w₂₃ : X₃ ⟶ (shiftFunctor C (1 : ℤ)).obj Z₂₃
  h₂₃ : Pretriangulated.Triangle.mk v₂₃ u₂₃ w₂₃ ∈ Pretriangulated.distinguishedTriangles
  v₁₃ : Z₁₃ ⟶ X₁
  w₁₃ : X₃ ⟶ (shiftFunctor C (1 : ℤ)).obj Z₁₃
  h₁₃ : Pretriangulated.Triangle.mk v₁₃ u₁₃ w₁₃ ∈ Pretriangulated.distinguishedTriangles
  t : Triangulated.Octahedron' h h₁₂ h₂₃ h₁₃
abbrev JFNewCat3519QInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNewCat3519QData C
open Classical in
noncomputable abbrev JFNewCat3519QLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNewCat3519QInputOf C) : Prop := letI := S.a; letI := S.z; letI := S.s; letI := S.b; letI := S.p; let u : Triangulated.Octahedron' S.h S.h₁₂ S.h₂₃ S.h₁₃ := Triangulated.Octahedron'.mk S.t.m₁ S.t.m₃ S.t.comm₁ S.t.comm₂ S.t.comm₃ S.t.comm₄ S.t.mem; u.m₁ ≫ S.v₁₃ = S.v₁₂
end RotatedOctahedralFace

section
structure JBIndependenceGroundOf (E : Type) [TopologicalSpace E] where
  d : IndepMatroid E
  s : Set E
  h : d.Indep s
  x : E
  hx : x ∈ s
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBIndependenceGroundPointOf (z : JBIndependenceGroundOf E) : E :=
  z.x
noncomputable abbrev JBIndependenceGroundTest0Of (z : JBIndependenceGroundOf E) : Prop :=
  ∃ b, (let m := (IndepMatroid.mk z.d.E z.d.Indep z.d.indep_empty z.d.indep_subset z.d.indep_aug z.d.indep_maximal z.d.subset_ground).matroid; Matroid.mk m.E m.IsBase m.Indep m.indep_iff' m.exists_isBase m.isBase_exchange m.maximality m.subset_ground).IsBase b ∧ z.s ⊆ b
noncomputable abbrev JBIndependenceGroundTest1Of (z : JBIndependenceGroundOf E) : Prop :=
  z.x ∈ (let m := (IndepMatroid.mk z.d.E z.d.Indep z.d.indep_empty z.d.indep_subset z.d.indep_aug z.d.indep_maximal z.d.subset_ground).matroid; Matroid.mk m.E m.IsBase m.Indep m.indep_iff' m.exists_isBase m.isBase_exchange m.maximality m.subset_ground).E
end
section
structure JBFocusedColorOf (E : Type) [TopologicalSpace E] where
  C : (E → Option ℕ) → ℕ
  d : Combinatorics.Line.ColorFocused C
  a : Combinatorics.Line.AlmostMono C
  h : a ∈ d.lines
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBFocusedColorPointOf (z : JBFocusedColorOf E) : E :=
  z.x
noncomputable abbrev JBFocusedColorTest0Of (z : JBFocusedColorOf E) : Prop :=
  z.a.line none z.x = (Combinatorics.Line.ColorFocused.mk (C := z.C) z.d.lines z.d.focus z.d.is_focused z.d.distinct_colors).focus z.x
noncomputable abbrev JBFocusedColorTest1Of (z : JBFocusedColorOf E) : Prop :=
  ((Combinatorics.Line.ColorFocused.mk (C := z.C) z.d.lines z.d.focus z.d.is_focused z.d.distinct_colors).lines.map Combinatorics.Line.AlmostMono.color).Nodup
end
section
structure JBEqualPartCountOf (E : Type) [TopologicalSpace E] where
  G : SimpleGraph E
  r : ℕ
  t : ℕ
  d : G.CompleteEquipartiteSubgraph r t
  s : Finset E
  h : s ∈ d.parts
  x : E
  hx : x ∈ s
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBEqualPartCountPointOf (z : JBEqualPartCountOf E) : E :=
  z.x
noncomputable abbrev JBEqualPartCountTest0Of (z : JBEqualPartCountOf E) : Prop :=
  (SimpleGraph.CompleteEquipartiteSubgraph.mk (G := z.G) (r := z.r) (t := z.t) z.d.parts z.d.card_parts z.d.card_mem_parts z.d.isCompleteBetween).verts.card = z.r * z.t
noncomputable abbrev JBEqualPartCountTest1Of (z : JBEqualPartCountOf E) : Prop :=
  ∀ s ∈ (SimpleGraph.CompleteEquipartiteSubgraph.mk (G := z.G) (r := z.r) (t := z.t) z.d.parts z.d.card_parts z.d.card_mem_parts z.d.isCompleteBetween).parts, s.card = z.t
end
section
structure JBConstraintCostOf (E : Type) [TopologicalSpace E] where
  G : ValuedCSP E ℕ
  t : G.Term ℕ
  x : E
  a : ℕ → E
  b : ℕ → E
  h : ∀ i, a (t.app i) = b (t.app i)
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBConstraintCostPointOf (z : JBConstraintCostOf E) : E :=
  z.x
noncomputable abbrev JBConstraintCostTest0Of (z : JBConstraintCostOf E) : Prop :=
  (ValuedCSP.Term.mk (Γ := z.G) z.t.n z.t.f z.t.inΓ z.t.app).evalSolution z.a = z.t.f (z.a ∘ z.t.app)
noncomputable abbrev JBConstraintCostTest1Of (z : JBConstraintCostOf E) : Prop :=
  (ValuedCSP.Term.mk (Γ := z.G) z.t.n z.t.f z.t.inΓ z.t.app).evalSolution z.a = (ValuedCSP.Term.mk (Γ := z.G) z.t.n z.t.f z.t.inΓ z.t.app).evalSolution z.b
end
section
structure JBIncidenceJoinOf (E : Type) [TopologicalSpace E] where
  L : Type
  m : Membership E L
  d : @Configuration.ProjectivePlane E L m
  x : E
  y : E
  h : x ≠ y
  l : L
  k : L
  g : l ≠ k
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBIncidenceJoinPointOf (z : JBIncidenceJoinOf E) : E :=
  z.x
noncomputable abbrev JBIncidenceJoinTest0Of (z : JBIncidenceJoinOf E) : Prop :=
  let _ := z.m; let _ := (let _ := z.m; let _ := z.d; let a := @Configuration.HasLines.mk E z.L z.m _ (@Configuration.HasLines.mkLine E z.L z.m z.d.toHasLines) (@Configuration.HasLines.mkLine_ax E z.L z.m z.d.toHasLines); let b := @Configuration.HasPoints.mk E z.L z.m _ (@Configuration.HasPoints.mkPoint E z.L z.m z.d.toHasPoints) (@Configuration.HasPoints.mkPoint_ax E z.L z.m z.d.toHasPoints); @Configuration.ProjectivePlane.mk E z.L z.m b (@Configuration.HasLines.mkLine E z.L z.m a) (@Configuration.HasLines.mkLine_ax E z.L z.m a) (@Configuration.ProjectivePlane.exists_config E z.L z.m z.d)); let l := Configuration.HasLines.mkLine (L := z.L) z.h; z.x ∈ l ∧ z.y ∈ l
noncomputable abbrev JBIncidenceJoinTest1Of (z : JBIncidenceJoinOf E) : Prop :=
  let _ := z.m; let _ := (let _ := z.m; let _ := z.d; let a := @Configuration.HasLines.mk E z.L z.m _ (@Configuration.HasLines.mkLine E z.L z.m z.d.toHasLines) (@Configuration.HasLines.mkLine_ax E z.L z.m z.d.toHasLines); let b := @Configuration.HasPoints.mk E z.L z.m _ (@Configuration.HasPoints.mkPoint E z.L z.m z.d.toHasPoints) (@Configuration.HasPoints.mkPoint_ax E z.L z.m z.d.toHasPoints); @Configuration.ProjectivePlane.mk E z.L z.m b (@Configuration.HasLines.mkLine E z.L z.m a) (@Configuration.HasLines.mkLine_ax E z.L z.m a) (@Configuration.ProjectivePlane.exists_config E z.L z.m z.d)); let x := Configuration.HasPoints.mkPoint (P := E) z.g; x ∈ z.l ∧ x ∈ z.k
end
section SuccessorBoundPresentation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3520QData (C : Type) where
  [a : Preorder C]
  t : SuccOrder C
  x : C
  y : C
  h : x < y
abbrev JFNewCat3520QInputOf (C : Type) := JFNewCat3520QData C
open Classical in
noncomputable abbrev JFNewCat3520QLawOf {C : Type} (S : JFNewCat3520QInputOf C) : Prop := letI := S.a; let t := SuccOrder.mk S.t.succ S.t.le_succ S.t.max_of_succ_le S.t.succ_le_of_lt; t.succ S.x ≤ S.y
end SuccessorBoundPresentation
section PredecessorBoundPresentation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3521QData (C : Type) where
  [a : Preorder C]
  t : PredOrder C
  x : C
  y : C
  h : x < y
abbrev JFNewCat3521QInputOf (C : Type) := JFNewCat3521QData C
open Classical in
noncomputable abbrev JFNewCat3521QLawOf {C : Type} (S : JFNewCat3521QInputOf C) : Prop := letI := S.a; let t := PredOrder.mk S.t.pred S.t.pred_le S.t.min_of_le_pred S.t.le_pred_of_lt; S.x ≤ t.pred S.y
end PredecessorBoundPresentation
section RootedAncestorPredecessor
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3522QData (C : Type) where
  [a : SemilatticeInf C]
  [b : OrderBot C]
  [p : PredOrder C]
  [h : IsPredArchimedean C]
  x : C
abbrev JFNewCat3522QInputOf (C : Type) := JFNewCat3522QData C
open Classical in
noncomputable abbrev JFNewCat3522QLawOf {C : Type} (S : JFNewCat3522QInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.p; letI := S.h; let t := RootedTree.mk C; t.predOrder.pred S.x ≤ S.x
end RootedAncestorPredecessor
section FiniteIntervalEnumeration
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3523QData (C : Type) where
  [p : Preorder C]
  t : LocallyFiniteOrder C
  a : C
  b : C
  x : C
abbrev JFNewCat3523QInputOf (C : Type) := JFNewCat3523QData C
open Classical in
noncomputable abbrev JFNewCat3523QLawOf {C : Type} (S : JFNewCat3523QInputOf C) : Prop := letI := S.p; let t := LocallyFiniteOrder.mk S.t.finsetIcc S.t.finsetIco S.t.finsetIoc S.t.finsetIoo S.t.finset_mem_Icc S.t.finset_mem_Ico S.t.finset_mem_Ioc S.t.finset_mem_Ioo; S.x ∈ t.finsetIco S.a S.b ↔ S.a ≤ S.x ∧ S.x < S.b
end FiniteIntervalEnumeration
section FiniteFinalSegmentEnumeration
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3524QData (C : Type) where
  [p : Preorder C]
  t : LocallyFiniteOrderTop C
  a : C
  x : C
abbrev JFNewCat3524QInputOf (C : Type) := JFNewCat3524QData C
open Classical in
noncomputable abbrev JFNewCat3524QLawOf {C : Type} (S : JFNewCat3524QInputOf C) : Prop := letI := S.p; let t := LocallyFiniteOrderTop.mk S.t.finsetIoi S.t.finsetIci S.t.finset_mem_Ici S.t.finset_mem_Ioi; S.x ∈ t.finsetIci S.a ↔ S.a ≤ S.x
end FiniteFinalSegmentEnumeration
section FiniteInitialSegmentEnumeration
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3525QData (C : Type) where
  [p : Preorder C]
  t : LocallyFiniteOrderBot C
  a : C
  x : C
abbrev JFNewCat3525QInputOf (C : Type) := JFNewCat3525QData C
open Classical in
noncomputable abbrev JFNewCat3525QLawOf {C : Type} (S : JFNewCat3525QInputOf C) : Prop := letI := S.p; let t := LocallyFiniteOrderBot.mk S.t.finsetIio S.t.finsetIic S.t.finset_mem_Iic S.t.finset_mem_Iio; S.x ∈ t.finsetIic S.a ↔ S.x ≤ S.a
end FiniteInitialSegmentEnumeration
section CongruenceMeetCompatibility
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3526QData (C : Type) where
  [a : Lattice C]
  r : Setoid C
  m : ∀ {w x y z}, r.r w x → r.r y z → r.r (w ⊓ y) (x ⊓ z)
  j : ∀ {w x y z}, r.r w x → r.r y z → r.r (w ⊔ y) (x ⊔ z)
  w : C
  x : C
  y : C
  z : C
  h : r.r w x
  k : r.r y z
abbrev JFNewCat3526QInputOf (C : Type) := JFNewCat3526QData C
open Classical in
noncomputable abbrev JFNewCat3526QLawOf {C : Type} (S : JFNewCat3526QInputOf C) : Prop := letI := S.a; let t := LatticeCon.mk S.r S.m S.j; t.r (S.w ⊓ S.y) (S.x ⊓ S.z)
end CongruenceMeetCompatibility
section MaximalPairJoinLaw
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3527QData (C : Type) where
  [a : Lattice C]
  t : JordanHolderLattice C
  x : C
  y : C
  z : C
  n : x ≠ y
abbrev JFNewCat3527QInputOf (C : Type) := JFNewCat3527QData C
open Classical in
noncomputable abbrev JFNewCat3527QLawOf {C : Type} (S : JFNewCat3527QInputOf C) : Prop := letI := S.a; let t := JordanHolderLattice.mk S.t.IsMaximal S.t.lt_of_isMaximal S.t.sup_eq_of_isMaximal S.t.isMaximal_inf_left_of_isMaximal_sup; t.IsMaximal S.x S.z → t.IsMaximal S.y S.z → S.x ⊔ S.y = S.z
end MaximalPairJoinLaw
section ContinuousChainSupremumLaw
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3528QData (C : Type) where
  [a : OmegaCompletePartialOrder C]
  D : Type
  [b : OmegaCompletePartialOrder D]
  f : C →o D
  h : ∀ c : OmegaCompletePartialOrder.Chain C, f (OmegaCompletePartialOrder.ωSup c) = OmegaCompletePartialOrder.ωSup (c.map f)
  c : OmegaCompletePartialOrder.Chain C
abbrev JFNewCat3528QInputOf (C : Type) := JFNewCat3528QData C
open Classical in
noncomputable abbrev JFNewCat3528QLawOf {C : Type} (S : JFNewCat3528QInputOf C) : Prop := letI := S.a; letI := S.b; let t := OmegaCompletePartialOrder.ContinuousHom.mk S.f S.h; t (OmegaCompletePartialOrder.ωSup S.c) = OmegaCompletePartialOrder.ωSup (S.c.map S.f)
end ContinuousChainSupremumLaw
section InverseSystemPartialEquivalence
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3529QData (C : Type) where
  [a : LinearOrder C]
  [b : SuccOrder C]
  F : C → Type
  X : C → Type
  f : ⦃i j : C⦄ → i ≤ j → F j → F i
  e : ⦃i : C⦄ → ¬IsMax i → F (Order.succ i) ≃ F i × X i
  A : Set C
  t : InverseSystem.PEquivOn f e A
  i : A
  x : F i
abbrev JFNewCat3529QInputOf (C : Type) := JFNewCat3529QData C
open Classical in
noncomputable abbrev JFNewCat3529QLawOf {C : Type} (S : JFNewCat3529QInputOf C) : Prop := letI := S.a; letI := S.b; let t : InverseSystem.PEquivOn S.f S.e S.A := InverseSystem.PEquivOn.mk S.t.equiv S.t.nat S.t.compat; (t.equiv S.i).symm (t.equiv S.i S.x) = S.x
end InverseSystemPartialEquivalence
section GradedCoverPreservation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3530QData (C : Type) where
  [a : Preorder C]
  D : Type
  [b : Preorder D]
  g : C → D
  m : StrictMono g
  h : ∀ ⦃x y⦄, x ⋖ y → g x ⋖ g y
  x : C
  y : C
  w : x ⋖ y
abbrev JFNewCat3530QInputOf (C : Type) := JFNewCat3530QData C
open Classical in
noncomputable abbrev JFNewCat3530QLawOf {C : Type} (S : JFNewCat3530QInputOf C) : Prop := letI := S.a; letI := S.b; let t := GradeOrder.mk S.g S.m S.h; t.grade S.x ⋖ t.grade S.y
end GradedCoverPreservation
section GradingMinPreservation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3531QData (C : Type) where
  [a : Preorder C]
  D : Type
  [b : Preorder D]
  [g : GradeOrder D C]
  h : ∀ ⦃x : C⦄, IsMin x → IsMin (g.grade x)
  x : C
  w : IsMin x
abbrev JFNewCat3531QInputOf (C : Type) := JFNewCat3531QData C
open Classical in
noncomputable abbrev JFNewCat3531QLawOf {C : Type} (S : JFNewCat3531QInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.g; let t : GradeMinOrder S.D C := GradeMinOrder.mk S.h; IsMin (t.grade S.x)
end GradingMinPreservation
section GradingMaxPreservation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3532QData (C : Type) where
  [a : Preorder C]
  D : Type
  [b : Preorder D]
  [g : GradeOrder D C]
  h : ∀ ⦃x : C⦄, IsMax x → IsMax (g.grade x)
  x : C
  w : IsMax x
abbrev JFNewCat3532QInputOf (C : Type) := JFNewCat3532QData C
open Classical in
noncomputable abbrev JFNewCat3532QLawOf {C : Type} (S : JFNewCat3532QInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.g; let t : GradeMaxOrder S.D C := GradeMaxOrder.mk S.h; IsMax (t.grade S.x)
end GradingMaxPreservation
section GradingBoundPreservation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3533QData (C : Type) where
  [a : Preorder C]
  D : Type
  [b : Preorder D]
  [g : GradeMinOrder D C]
  h : ∀ ⦃x : C⦄, IsMax x → IsMax (g.grade x)
  x : C
  w : IsMax x
abbrev JFNewCat3533QInputOf (C : Type) := JFNewCat3533QData C
open Classical in
noncomputable abbrev JFNewCat3533QLawOf {C : Type} (S : JFNewCat3533QInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.g; let t : GradeBoundedOrder S.D C := GradeBoundedOrder.mk S.h; IsMax (t.grade S.x)
end GradingBoundPreservation
section StandardComparisonTrichotomy
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3534QData (C : Type) where
  t : LinearOrder.OfStdArgs C
  x : C
  y : C
abbrev JFNewCat3534QInputOf (C : Type) := JFNewCat3534QData C
open Classical in
noncomputable abbrev JFNewCat3534QLawOf {C : Type} (S : JFNewCat3534QInputOf C) : Prop := let p := Preorder.OfStdArgs.mk S.t.le S.t.lt S.t.lawfulOrderLT S.t.isPreorder; let q := PartialOrder.OfStdArgs.mk p S.t.isPartialOrder; let u := LinearOrder.OfStdArgs.mk q S.t.isLinearOrder S.t.decidableLE S.t.decidableEq S.t.decidableLT S.t.min S.t.max S.t.lawfulOrderLeftLeaningMin S.t.lawfulOrderLeftLeaningMax S.t.ord S.t.lawfulOrderOrd; letI := LinearOrder.ofStd C u; S.x < S.y ∨ S.x = S.y ∨ S.y < S.x
end StandardComparisonTrichotomy
section LatticeMeetDistribution
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3535QData (C : Type) where
  t : DistribLattice C
  x : C
  y : C
  z : C
abbrev JFNewCat3535QInputOf (C : Type) := JFNewCat3535QData C
open Classical in
noncomputable abbrev JFNewCat3535QLawOf {C : Type} (S : JFNewCat3535QInputOf C) : Prop := letI := @DistribLattice.mk C S.t.toLattice S.t.le_sup_inf; S.x ⊓ (S.y ⊔ S.z) = S.x ⊓ S.y ⊔ S.x ⊓ S.z
end LatticeMeetDistribution
section RelativeComplementDecomposition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3536QData (C : Type) where
  t : GeneralizedBooleanAlgebra C
  x : C
  y : C
abbrev JFNewCat3536QInputOf (C : Type) := JFNewCat3536QData C
open Classical in
noncomputable abbrev JFNewCat3536QLawOf {C : Type} (S : JFNewCat3536QInputOf C) : Prop := letI := @GeneralizedBooleanAlgebra.mk C S.t.toDistribLattice S.t.toSDiff S.t.toBot S.t.sup_inf_sdiff S.t.inf_inf_sdiff; (S.x ⊓ S.y) ⊔ (S.x \ S.y) = S.x
end RelativeComplementDecomposition
section BooleanComplementIntersection
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3537QData (C : Type) where
  t : BooleanAlgebra C
  x : C
abbrev JFNewCat3537QInputOf (C : Type) := JFNewCat3537QData C
open Classical in
noncomputable abbrev JFNewCat3537QLawOf {C : Type} (S : JFNewCat3537QInputOf C) : Prop := letI := @BooleanAlgebra.mk C S.t.toDistribLattice S.t.toCompl S.t.toSDiff S.t.toHImp S.t.toTop S.t.toBot S.t.inf_compl_le_bot S.t.top_le_sup_compl S.t.le_top S.t.bot_le S.t.sdiff_eq S.t.himp_eq; S.x ⊓ S.xᶜ = ⊥
end BooleanComplementIntersection
section ArbitraryJoinBound
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3538QData (C : Type) where
  t : CompleteLattice C
  A : Set C
  y : C
  h : ∀ x ∈ A, t.le x y
abbrev JFNewCat3538QInputOf (C : Type) := JFNewCat3538QData C
open Classical in
noncomputable abbrev JFNewCat3538QLawOf {C : Type} (S : JFNewCat3538QInputOf C) : Prop := letI := @CompleteLattice.mk C S.t.toLattice S.t.toSupSet S.t.isLUB_sSup S.t.toInfSet S.t.isGLB_sInf S.t.toBoundedOrder; sSup S.A ≤ S.y
end ArbitraryJoinBound
section CompleteBooleanComplementJoin
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3539QData (C : Type) where
  t : CompleteBooleanAlgebra C
  x : C
abbrev JFNewCat3539QInputOf (C : Type) := JFNewCat3539QData C
open Classical in
noncomputable abbrev JFNewCat3539QLawOf {C : Type} (S : JFNewCat3539QInputOf C) : Prop := letI := @CompleteBooleanAlgebra.mk C S.t.toCompleteLattice S.t.le_sup_inf S.t.toCompl S.t.toSDiff S.t.toHImp S.t.inf_compl_le_bot S.t.top_le_sup_compl S.t.sdiff_eq S.t.himp_eq; S.x ⊔ S.xᶜ = ⊤
end CompleteBooleanComplementJoin
section CompleteDistributionResidual
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3540QData (C : Type) where
  t : CompleteDistribLattice C
  x : C
  y : C
  z : C
abbrev JFNewCat3540QInputOf (C : Type) := JFNewCat3540QData C
open Classical in
noncomputable abbrev JFNewCat3540QLawOf {C : Type} (S : JFNewCat3540QInputOf C) : Prop := letI := @CompleteDistribLattice.mk C S.t.toFrame S.t.toSDiff S.t.sdiff_le_iff S.t.toHNot S.t.top_sdiff; S.x \ S.y ≤ S.z ↔ S.x ≤ S.y ⊔ S.z
end CompleteDistributionResidual
section AtomicBooleanChoiceDistribution
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3541QData (C : Type) where
  t : CompleteAtomicBooleanAlgebra C
  I : Type
  J : I → Type
  f : ∀ i, J i → C
abbrev JFNewCat3541QInputOf (C : Type) := JFNewCat3541QData C
open Classical in
noncomputable abbrev JFNewCat3541QLawOf {C : Type} (S : JFNewCat3541QInputOf C) : Prop := letI := @CompleteAtomicBooleanAlgebra.mk C S.t.toCompleteBooleanAlgebra S.t.iInf_iSup_eq; (⨅ i, ⨆ j, S.f i j) = ⨆ g : (∀ i, S.J i), ⨅ i, S.f i (g i)
end AtomicBooleanChoiceDistribution
section CompleteLatticeChoiceDistribution
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3542QData (C : Type) where
  t : CompletelyDistribLattice C
  I : Type
  J : I → Type
  f : ∀ i, J i → C
abbrev JFNewCat3542QInputOf (C : Type) := JFNewCat3542QData C
open Classical in
noncomputable abbrev JFNewCat3542QLawOf {C : Type} (S : JFNewCat3542QInputOf C) : Prop := letI := @CompletelyDistribLattice.mk C S.t.toCompleteLattice S.t.toHImp S.t.le_himp_iff S.t.toCompl S.t.himp_bot S.t.toSDiff S.t.sdiff_le_iff S.t.toHNot S.t.top_sdiff S.t.iInf_iSup_eq; (⨅ i, ⨆ j, S.f i j) = ⨆ g : (∀ i, S.J i), ⨅ i, S.f i (g i)
end CompleteLatticeChoiceDistribution
section CompleteOrderJoinComparison
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3543QData (C : Type) where
  t : CompleteLinearOrder C
  A : Set C
  x : C
abbrev JFNewCat3543QInputOf (C : Type) := JFNewCat3543QData C
open Classical in
noncomputable abbrev JFNewCat3543QLawOf {C : Type} (S : JFNewCat3543QInputOf C) : Prop := letI := @CompleteLinearOrder.mk C S.t.toCompleteLattice S.t.toHImp S.t.le_himp_iff S.t.toCompl S.t.himp_bot S.t.toSDiff S.t.sdiff_le_iff S.t.toHNot S.t.top_sdiff S.t.toOrd S.t.le_total S.t.toDecidableLE S.t.toDecidableEq S.t.toDecidableLT S.t.compare_eq_compareOfLessAndEq; sSup S.A ≤ S.x ∨ S.x ≤ sSup S.A
end CompleteOrderJoinComparison
section ConditionalOrderLeastBound
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3544QData (C : Type) where
  t : ConditionallyCompleteLinearOrder C
  A : Set C
  n : A.Nonempty
  b : ∃ y, ∀ ⦃x⦄, x ∈ A → t.le x y
abbrev JFNewCat3544QInputOf (C : Type) := JFNewCat3544QData C
open Classical in
noncomputable abbrev JFNewCat3544QLawOf {C : Type} (S : JFNewCat3544QInputOf C) : Prop := letI := @ConditionallyCompleteLinearOrder.mk C S.t.toConditionallyCompleteLattice S.t.toOrd S.t.le_total S.t.toDecidableLE S.t.toDecidableEq S.t.toDecidableLT S.t.csSup_of_not_bddAbove S.t.csInf_of_not_bddBelow S.t.compare_eq_compareOfLessAndEq; IsLUB S.A (sSup S.A)
end ConditionalOrderLeastBound
section ConditionalOrderEmptyJoin
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3545QData (C : Type) where
  t : ConditionallyCompleteLinearOrderBot C
  x : C
abbrev JFNewCat3545QInputOf (C : Type) := JFNewCat3545QData C
open Classical in
noncomputable abbrev JFNewCat3545QLawOf {C : Type} (S : JFNewCat3545QInputOf C) : Prop := letI := @ConditionallyCompleteLinearOrderBot.mk C S.t.toConditionallyCompleteLinearOrder S.t.toOrderBot S.t.csSup_empty; sSup (∅ : Set C) ≤ S.x
end ConditionalOrderEmptyJoin

section
structure JBReflexivePushOf (E : Type) [TopologicalSpace E] where
  q : CategoryTheory.ReflQuiver.{1} E
  f : @CategoryTheory.ReflPrefunctor E q E q
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBReflexivePushFirstOf (z : JBReflexivePushOf E) : E :=
  let _ := z.q; (@CategoryTheory.ReflPrefunctor.mk E (@CategoryTheory.ReflQuiver.mk E z.q.toQuiver (@CategoryTheory.ReflQuiver.id E z.q)) E (@CategoryTheory.ReflQuiver.mk E z.q.toQuiver (@CategoryTheory.ReflQuiver.id E z.q)) z.f.toPrefunctor z.f.map_id).toPrefunctor.obj z.x
noncomputable abbrev JBReflexivePushSecondOf (z : JBReflexivePushOf E) : E :=
  let _ := z.q; z.f.toPrefunctor.obj z.x
noncomputable abbrev JBReflexivePushTest0Of (z : JBReflexivePushOf E) : Prop :=
  let _ := z.q; let F := (@CategoryTheory.ReflPrefunctor.mk E (@CategoryTheory.ReflQuiver.mk E z.q.toQuiver (@CategoryTheory.ReflQuiver.id E z.q)) E (@CategoryTheory.ReflQuiver.mk E z.q.toQuiver (@CategoryTheory.ReflQuiver.id E z.q)) z.f.toPrefunctor z.f.map_id).toPrefunctor; Quiver.PushQuiver.arrow (σ := F.obj) (F.map (CategoryTheory.ReflQuiver.id z.x)) = Quiver.PushQuiver.arrow (σ := F.obj) (CategoryTheory.ReflQuiver.id (F.obj z.x))
end
section
structure JBReversedArrowsOf (E : Type) [TopologicalSpace E] where
  q : Quiver.{1} E
  d : @Quiver.HasInvolutiveReverse E q
  x : E
  y : E
  f : @Quiver.Hom E q x y
  g : @Quiver.Hom E q x y
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBReversedArrowsPointOf (z : JBReversedArrowsOf E) : E :=
  z.x
noncomputable abbrev JBReversedArrowsTest0Of (z : JBReversedArrowsOf E) : Prop :=
  let _ := z.q; let _ := @Quiver.HasInvolutiveReverse.mk E z.q (@Quiver.HasReverse.mk E z.q (@Quiver.HasReverse.reverse' E z.q z.d.toHasReverse)) (@Quiver.HasInvolutiveReverse.inv' E z.q z.d); Quiver.reverse (Quiver.reverse z.f) = z.f
noncomputable abbrev JBReversedArrowsTest1Of (z : JBReversedArrowsOf E) : Prop :=
  let _ := z.q; let _ := @Quiver.HasInvolutiveReverse.mk E z.q (@Quiver.HasReverse.mk E z.q (@Quiver.HasReverse.reverse' E z.q z.d.toHasReverse)) (@Quiver.HasInvolutiveReverse.inv' E z.q z.d); Quiver.reverse z.f = Quiver.reverse z.g → z.f = z.g
end
section
structure JBUniquePathRootOf (E : Type) [TopologicalSpace E] where
  q : Quiver.{1} E
  d : @Quiver.Arborescence E q
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBUniquePathRootFirstOf (z : JBUniquePathRootOf E) : E :=
  let _ := z.q; let _ := @Quiver.Arborescence.mk E z.q (@Quiver.Arborescence.root E z.q z.d) (@Quiver.Arborescence.uniquePath E z.q z.d); Quiver.root E
noncomputable abbrev JBUniquePathRootSecondOf (z : JBUniquePathRootOf E) : E :=
  @Quiver.Arborescence.root E z.q z.d
noncomputable abbrev JBUniquePathRootTest0Of (z : JBUniquePathRootOf E) : Prop :=
  let _ := z.q; let _ := @Quiver.Arborescence.mk E z.q (@Quiver.Arborescence.root E z.q z.d) (@Quiver.Arborescence.uniquePath E z.q z.d); ∃! _p : Quiver.Path (Quiver.root E) z.x, True
end
section
structure JBScalarSchreierOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  a : ℕ → ℝ
  x : E
  i : ℕ
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBScalarSchreierFirstOf (z : JBScalarSchreierOf E) : E :=
  (Quiver.SchreierGraph.ofVertex (_ι := z.a) z.x).toVertex
noncomputable abbrev JBScalarSchreierSecondOf (z : JBScalarSchreierOf E) : E :=
  z.x
noncomputable abbrev JBScalarSchreierTest0Of (z : JBScalarSchreierOf E) : Prop :=
  ∃ e : Quiver.Hom (Quiver.SchreierGraph.ofVertex (_ι := z.a) z.x) (z.a z.i • (Quiver.SchreierGraph.ofVertex (_ι := z.a) z.x)), e.val = z.i
end
section
structure JBMellinReflectionOf (E : Type) [TopologicalSpace E] where
  d : WeakFEPair ℂ
  a : ℝ
  h : 0 < a
  g : ContinuousMap ℂ E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBMellinReflectionFirstOf (z : JBMellinReflectionOf E) : E :=
  z.g ((WeakFEPair.mk (E := ℂ) z.d.f z.d.g z.d.k z.d.ε z.d.f₀ z.d.g₀ z.d.hf_int z.d.hg_int z.d.hk z.d.hε z.d.h_feq z.d.hf_top z.d.hg_top).symm.f z.a)
noncomputable abbrev JBMellinReflectionSecondOf (z : JBMellinReflectionOf E) : E :=
  z.g (z.d.g z.a)
noncomputable abbrev JBMellinReflectionTest0Of (z : JBMellinReflectionOf E) : Prop :=
  (WeakFEPair.mk (E := ℂ) z.d.f z.d.g z.d.k z.d.ε z.d.f₀ z.d.g₀ z.d.hf_int z.d.hg_int z.d.hk z.d.hε z.d.h_feq z.d.hf_top z.d.hg_top).f (1 / z.a) = (z.d.ε * ↑(z.a ^ z.d.k)) • z.d.g z.a
end
section
structure JBResiduePartitionOf (E : Type) [TopologicalSpace E] where
  v : AbsoluteValue ℤ ℤ
  d : v.IsAdmissible
  x : E
  ε : ℝ
  h : 0 < ε
  b : ℤ
  hb : b ≠ 0
  n : ℕ
  f : E → Fin n → ℤ
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBResiduePartitionPointOf (z : JBResiduePartitionOf E) : E :=
  z.x
noncomputable abbrev JBResiduePartitionTest0Of (z : JBResiduePartitionOf E) : Prop :=
  ∃ t : Fin z.n → Fin ((AbsoluteValue.IsAdmissible.mk (abv := z.v) z.d.toIsEuclidean z.d.card z.d.exists_partition').card z.ε), ∀ i j, t i = t j → (z.v (z.f z.x j % z.b - z.f z.x i % z.b) : ℝ) < z.v z.b • z.ε
noncomputable abbrev JBResiduePartitionTest1Of (z : JBResiduePartitionOf E) : Prop :=
  ∀ A : Fin ((AbsoluteValue.IsAdmissible.mk (abv := z.v) z.d.toIsEuclidean z.d.card z.d.exists_partition').card z.ε ^ Fintype.card (Fin 2)).succ → Fin 2 → ℤ, ∃ i j, i ≠ j ∧ ∀ k, (z.v (A j k % z.b - A i k % z.b) : ℝ) < z.v z.b • z.ε
end
section
structure JBSieveDensityOf (E : Type) [TopologicalSpace E] where
  f : E → BoundingSieve
  x : E
  p : ℕ
  hp : p.Prime
  h : p ∣ (f x).prodPrimes
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBSieveDensityPointOf (z : JBSieveDensityOf E) : E :=
  z.x
noncomputable abbrev JBSieveDensityTest0Of (z : JBSieveDensityOf E) : Prop :=
  let d := BoundingSieve.mk (z.f z.x).support (z.f z.x).prodPrimes (z.f z.x).prodPrimes_squarefree (z.f z.x).weights (z.f z.x).weights_nonneg (z.f z.x).totalMass (z.f z.x).nu (z.f z.x).nu_mult (z.f z.x).nu_pos_of_prime (z.f z.x).nu_lt_one_of_prime; 0 < d.nu z.p ∧ d.nu z.p < 1
noncomputable abbrev JBSieveDensityTest1Of (z : JBSieveDensityOf E) : Prop :=
  ∀ n, 0 ≤ (BoundingSieve.mk (z.f z.x).support (z.f z.x).prodPrimes (z.f z.x).prodPrimes_squarefree (z.f z.x).weights (z.f z.x).weights_nonneg (z.f z.x).totalMass (z.f z.x).nu (z.f z.x).nu_mult (z.f z.x).nu_pos_of_prime (z.f z.x).nu_lt_one_of_prime).weights n
end
section
structure JBHeightBoundOf (E : Type) [Field E] where
  d : Height.AdmissibleAbsValues E
  x : E
variable {E : Type} [Field E]
noncomputable abbrev JBHeightBoundPointOf (z : JBHeightBoundOf E) : E :=
  z.x
noncomputable abbrev JBHeightBoundTest0Of (z : JBHeightBoundOf E) : Prop :=
  let _ := Height.AdmissibleAbsValues.mk (@Height.AdmissibleAbsValues.archAbsVal E _ z.d) (@Height.AdmissibleAbsValues.nonarchAbsVal E _ z.d) (@Height.AdmissibleAbsValues.isNonarchimedean E _ z.d) (@Height.AdmissibleAbsValues.hasFiniteMulSupport E _ z.d) (@Height.AdmissibleAbsValues.product_formula E _ z.d); 1 ≤ Height.mulHeight₁ z.x
noncomputable abbrev JBHeightBoundTest1Of (z : JBHeightBoundOf E) : Prop :=
  let _ := Height.AdmissibleAbsValues.mk (@Height.AdmissibleAbsValues.archAbsVal E _ z.d) (@Height.AdmissibleAbsValues.nonarchAbsVal E _ z.d) (@Height.AdmissibleAbsValues.isNonarchimedean E _ z.d) (@Height.AdmissibleAbsValues.hasFiniteMulSupport E _ z.d) (@Height.AdmissibleAbsValues.product_formula E _ z.d); Height.mulHeight₁ (1 : E) = 1
end
section
structure JBQuotientInterpretationOf (E : Type) [TopologicalSpace E] where
  L : FirstOrder.Language.{0,0}
  s : Setoid E
  d : L.Prestructure s
  n : ℕ
  f : L.Functions (n+1)
  r : L.Relations (n+1)
  a : Fin (n+1) → E
  x : E
  h : a 0 = x
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBQuotientInterpretationPointOf (z : JBQuotientInterpretationOf E) : E :=
  z.x
noncomputable abbrev JBQuotientInterpretationTest0Of (z : JBQuotientInterpretationOf E) : Prop :=
  let _ := FirstOrder.Language.Prestructure.mk (L := z.L) (s := z.s) z.d.toStructure z.d.fun_equiv z.d.rel_equiv; FirstOrder.Language.Structure.funMap z.f (fun i => Quotient.mk z.s (z.a i)) = Quotient.mk z.s (@FirstOrder.Language.Structure.funMap z.L E z.d.toStructure _ z.f z.a)
noncomputable abbrev JBQuotientInterpretationTest1Of (z : JBQuotientInterpretationOf E) : Prop :=
  let _ := FirstOrder.Language.Prestructure.mk (L := z.L) (s := z.s) z.d.toStructure z.d.fun_equiv z.d.rel_equiv; FirstOrder.Language.Structure.RelMap z.r (fun i => Quotient.mk z.s (z.a i)) ↔ @FirstOrder.Language.Structure.RelMap z.L E z.d.toStructure _ z.r z.a
end
section
structure JBInterpretedArithmeticOf (E : Type) [Ring E] where
  d : FirstOrder.Ring.CompatibleRing E
  x : E
  a : Fin 2 → E
  h : a 0 = x
variable {E : Type} [Ring E]
noncomputable abbrev JBInterpretedArithmeticPointOf (z : JBInterpretedArithmeticOf E) : E :=
  z.x
noncomputable abbrev JBInterpretedArithmeticTest0Of (z : JBInterpretedArithmeticOf E) : Prop :=
  @FirstOrder.Language.Structure.funMap FirstOrder.Language.ring E (@FirstOrder.Ring.CompatibleRing.toStructure E _ _ _ _ _ (@FirstOrder.Ring.CompatibleRing.mk E _ _ _ _ _ (@FirstOrder.Ring.CompatibleRing.toStructure E _ _ _ _ _ z.d) (@FirstOrder.Ring.CompatibleRing.funMap_add E _ _ _ _ _ z.d) (@FirstOrder.Ring.CompatibleRing.funMap_mul E _ _ _ _ _ z.d) (@FirstOrder.Ring.CompatibleRing.funMap_neg E _ _ _ _ _ z.d) (@FirstOrder.Ring.CompatibleRing.funMap_zero E _ _ _ _ _ z.d) (@FirstOrder.Ring.CompatibleRing.funMap_one E _ _ _ _ _ z.d))) 2 FirstOrder.Ring.addFunc z.a = z.x + z.a 1
noncomputable abbrev JBInterpretedArithmeticTest1Of (z : JBInterpretedArithmeticOf E) : Prop :=
  @FirstOrder.Language.Structure.funMap FirstOrder.Language.ring E (@FirstOrder.Ring.CompatibleRing.toStructure E _ _ _ _ _ (@FirstOrder.Ring.CompatibleRing.mk E _ _ _ _ _ (@FirstOrder.Ring.CompatibleRing.toStructure E _ _ _ _ _ z.d) (@FirstOrder.Ring.CompatibleRing.funMap_add E _ _ _ _ _ z.d) (@FirstOrder.Ring.CompatibleRing.funMap_mul E _ _ _ _ _ z.d) (@FirstOrder.Ring.CompatibleRing.funMap_neg E _ _ _ _ _ z.d) (@FirstOrder.Ring.CompatibleRing.funMap_zero E _ _ _ _ _ z.d) (@FirstOrder.Ring.CompatibleRing.funMap_one E _ _ _ _ _ z.d))) 2 FirstOrder.Ring.mulFunc z.a = z.x * z.a 1
end
section
structure JBSetRepresentativeOf (E : Type) [TopologicalSpace E] where
  n : ℕ
  f : (Fin n → ZFSet.{0}) → ZFSet.{0}
  d : ZFSet.Definable n f
  x : E
  a : E → Fin n → PSet.{0}
  b : E → Fin n → PSet.{0}
  h : ∀ i, ZFSet.mk (a x i) = ZFSet.mk (b x i)
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBSetRepresentativePointOf (z : JBSetRepresentativeOf E) : E :=
  z.x
noncomputable abbrev JBSetRepresentativeTest0Of (z : JBSetRepresentativeOf E) : Prop :=
  ZFSet.mk (@ZFSet.Definable.out z.n z.f (@ZFSet.Definable.mk z.n z.f (@ZFSet.Definable.out z.n z.f z.d) (@ZFSet.Definable.mk_out z.n z.f z.d)) (z.a z.x)) = z.f (fun i => ZFSet.mk (z.a z.x i))
noncomputable abbrev JBSetRepresentativeTest1Of (z : JBSetRepresentativeOf E) : Prop :=
  ZFSet.mk (@ZFSet.Definable.out z.n z.f (@ZFSet.Definable.mk z.n z.f (@ZFSet.Definable.out z.n z.f z.d) (@ZFSet.Definable.mk_out z.n z.f z.d)) (z.a z.x)) = ZFSet.mk (@ZFSet.Definable.out z.n z.f (@ZFSet.Definable.mk z.n z.f (@ZFSet.Definable.out z.n z.f z.d) (@ZFSet.Definable.mk_out z.n z.f z.d)) (z.b z.x))
end
section WTreeRootPathValue
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3546QData (C : Type) where
  n : ℕ
  P : MvPFunctor.{0} (n + 1)
  a : P.A
  f : P.last.B a → P.last.W
  i : Fin2 n
  g : TypeVec.Arrow (P.WPath ⟨a, f⟩) (fun _ => C)
  c : P.drop.B a i
abbrev JFNewCat3546QInputOf (C : Type) := JFNewCat3546QData C
open Classical in
noncomputable abbrev JFNewCat3546QLawOf {C : Type} (S : JFNewCat3546QInputOf C) : Prop := S.g S.i (@MvPFunctor.WPath.root S.n S.P S.a S.f S.i S.c) = S.P.wPathDestLeft S.g S.i S.c
end WTreeRootPathValue
section WTreeChildPathValue
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3547QData (C : Type) where
  n : ℕ
  P : MvPFunctor.{0} (n + 1)
  a : P.A
  f : P.last.B a → P.last.W
  i : Fin2 n
  g : TypeVec.Arrow (P.WPath ⟨a, f⟩) (fun _ => C)
  j : P.last.B a
  c : P.WPath (f j) i
abbrev JFNewCat3547QInputOf (C : Type) := JFNewCat3547QData C
open Classical in
noncomputable abbrev JFNewCat3547QLawOf {C : Type} (S : JFNewCat3547QInputOf C) : Prop := S.g S.i (@MvPFunctor.WPath.child S.n S.P S.a S.f S.i S.j S.c) = S.P.wPathDestRight S.g S.j S.i S.c
end WTreeChildPathValue
section MTreeRootPathValue
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3548QData (C : Type) where
  n : ℕ
  P : MvPFunctor.{0} (n + 1)
  a : P.A
  f : P.last.B a → P.last.M
  i : Fin2 n
  x : P.last.M
  h : PFunctor.M.dest x = ⟨a, f⟩
  g : TypeVec.Arrow (MvPFunctor.M.Path P x) (fun _ => C)
  c : P.drop.B a i
abbrev JFNewCat3548QInputOf (C : Type) := JFNewCat3548QData C
open Classical in
noncomputable abbrev JFNewCat3548QLawOf {C : Type} (S : JFNewCat3548QInputOf C) : Prop := S.g S.i (@MvPFunctor.M.Path.root S.n S.P S.x S.a S.f S.h S.i S.c) = MvPFunctor.M.pathDestLeft S.P S.h S.g S.i S.c
end MTreeRootPathValue
section MTreeChildPathValue
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3549QData (C : Type) where
  n : ℕ
  P : MvPFunctor.{0} (n + 1)
  a : P.A
  f : P.last.B a → P.last.M
  i : Fin2 n
  x : P.last.M
  h : PFunctor.M.dest x = ⟨a, f⟩
  g : TypeVec.Arrow (MvPFunctor.M.Path P x) (fun _ => C)
  j : P.last.B a
  c : MvPFunctor.M.Path P (f j) i
abbrev JFNewCat3549QInputOf (C : Type) := JFNewCat3549QData C
open Classical in
noncomputable abbrev JFNewCat3549QLawOf {C : Type} (S : JFNewCat3549QInputOf C) : Prop := S.g S.i (@MvPFunctor.M.Path.child S.n S.P S.x S.a S.f S.h S.j S.i S.c) = MvPFunctor.M.pathDestRight S.P S.h S.g S.j S.i S.c
end MTreeChildPathValue
section PolynomialQuotientRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3550QData (C : Type) where
  F : Type → Type
  t : QPF.{0,0,0} F
  x : F C
abbrev JFNewCat3550QInputOf (C : Type) := JFNewCat3550QData C
open Classical in
noncomputable abbrev JFNewCat3550QLawOf {C : Type} (S : JFNewCat3550QInputOf C) : Prop := letI := S.t.toFunctor; let t : QPF.{0,0,0} S.F := QPF.mk S.t.P S.t.abs S.t.repr S.t.abs_repr S.t.abs_map; t.abs (t.repr S.x) = S.x
end PolynomialQuotientRecovery
section MultivariateQuotientRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3551QData (C : Type) where
  n : ℕ
  F : TypeVec.{0} n → Type
  t : MvQPF F
  A : C → TypeVec.{0} n
  i : C
  x : F (A i)
abbrev JFNewCat3551QInputOf (C : Type) := JFNewCat3551QData C
open Classical in
noncomputable abbrev JFNewCat3551QLawOf {C : Type} (S : JFNewCat3551QInputOf C) : Prop := letI := S.t.toMvFunctor; let t : MvQPF S.F := MvQPF.mk S.t.P S.t.abs S.t.repr S.t.abs_repr S.t.abs_map; t.abs (t.repr S.x) = S.x
end MultivariateQuotientRecovery
section MonomialExponentAddition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3552QData (C : Type) where
  t : MonomialOrder C
  x : C →₀ ℕ
  y : C →₀ ℕ
abbrev JFNewCat3552QInputOf (C : Type) := JFNewCat3552QData C
open Classical in
noncomputable abbrev JFNewCat3552QLawOf {C : Type} (S : JFNewCat3552QInputOf C) : Prop := let t : MonomialOrder C := MonomialOrder.mk S.t.syn S.t.addCommMonoidSyn S.t.linearOrderSyn S.t.isOrderedAddMonoid_syn S.t.toSyn S.t.toSyn_monotone S.t.wellFoundedLT_syn; t.toSyn (S.x + S.y) = t.toSyn S.x + t.toSyn S.y
end MonomialExponentAddition
section FiniteNeighborhoodIncidence
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNewCat3553QData (C : Type) where
  [a : TopologicalSpace C]
  F : Ctop.Realizer.{0,0} C
  I : Type
  A : I → Set C
  b : ∀ x, {s // x ∈ F.F s}
  h : ∀ x : C, Fintype { i | (A i ∩ F.F (b x)).Nonempty }
  x : C
abbrev JFNewCat3553QInputOf (C : Type) := JFNewCat3553QData C
open Classical in
noncomputable abbrev JFNewCat3553QLawOf {C : Type} (S : JFNewCat3553QInputOf C) : Prop := letI := S.a; let t : LocallyFinite.Realizer S.F S.A := LocallyFinite.Realizer.mk S.b S.h; Set.Finite { i | (S.A i ∩ S.F.F (t.bas S.x)).Nonempty }
end FiniteNeighborhoodIncidence

section
structure JBEncodedIdentityOf (E : Type) [TopologicalSpace E] where
  e : E → List Bool
  h : Function.Injective e
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBEncodedIdentityPointOf (z : JBEncodedIdentityOf E) : E :=
  z.x
noncomputable abbrev JBEncodedIdentityTest0Of (z : JBEncodedIdentityOf E) : Prop :=
  let m := Turing.FinTM2.mk (K := Unit) () () (fun _ => Bool) Unit () Unit () (fun _ => Turing.TM2.Stmt.halt); m.step (Turing.initList m (z.e z.x)) = some (Turing.haltList m (z.e z.x))
noncomputable abbrev JBEncodedIdentityTest1Of (z : JBEncodedIdentityOf E) : Prop :=
  ((Turing.TM2Computable.mk (ea := z.e) (eb := z.e) (f := id) (Turing.TM2ComputableAux.mk (Turing.FinTM2.mk (K := Unit) () () (fun _ => Bool) Unit () Unit () (fun _ => Turing.TM2.Stmt.halt)) (Equiv.refl Bool) (Equiv.refl Bool)) (Turing.idComputable z.e).outputsFun).outputsFun z.x).steps = 1
end
section
structure JBPolynomialRunOf (E : Type) [TopologicalSpace E] where
  e : E → List Bool
  h : Function.Injective e
  f : E → E
  d : Turing.TM2ComputableInPolyTime e e f
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBPolynomialRunPointOf (z : JBPolynomialRunOf E) : E :=
  z.x
noncomputable abbrev JBPolynomialRunTest0Of (z : JBPolynomialRunOf E) : Prop :=
  ((let d := Turing.TM2ComputableInPolyTime.mk (ea := z.e) (eb := z.e) (f := z.f) z.d.toTM2ComputableAux z.d.time z.d.outputsFun; Turing.TM2ComputableInTime.mk (ea := z.e) (eb := z.e) (f := z.f) d.toTM2ComputableAux (fun n => d.time.eval n) d.outputsFun).outputsFun z.x).steps ≤ z.d.time.eval (z.e z.x).length
noncomputable abbrev JBPolynomialRunTest1Of (z : JBPolynomialRunOf E) : Prop :=
  ((let d := Turing.TM2ComputableInPolyTime.mk (ea := z.e) (eb := z.e) (f := z.f) z.d.toTM2ComputableAux z.d.time z.d.outputsFun; Turing.TM2ComputableInTime.mk (ea := z.e) (eb := z.e) (f := z.f) d.toTM2ComputableAux (fun n => d.time.eval n) d.outputsFun).toTM2Computable.outputsFun z.x).steps = (z.d.outputsFun z.x).steps
end
section
structure JBPrimitiveDecodingOf (E : Type) [TopologicalSpace E] where
  d : Primcodable E
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBPrimitiveDecodingPointOf (z : JBPrimitiveDecodingOf E) : E :=
  z.x
noncomputable abbrev JBPrimitiveDecodingTest0Of (z : JBPrimitiveDecodingOf E) : Prop :=
  let _ := @Primcodable.mk E z.d.toEncodable (@Primcodable.prim E z.d); Encodable.decode (Encodable.encode z.x) = some z.x
noncomputable abbrev JBPrimitiveDecodingTest1Of (z : JBPrimitiveDecodingOf E) : Prop :=
  let _ := @Primcodable.mk E z.d.toEncodable (@Primcodable.prim E z.d); PrimrecPred (fun n => n ∈ Set.range (Encodable.encode : E → ℕ))
end
section
structure JBRecurrenceShrinkageOf (E : Type) [TopologicalSpace E] where
  k : ℕ
  T : ℕ → ℝ
  g : ℝ → ℝ
  a : Fin (k+1) → ℝ
  b : Fin (k+1) → ℝ
  r : Fin (k+1) → ℕ → ℕ
  d : AkraBazziRecurrence T g a b r
  n : E → ℕ
  x : E
  h : d.n₀ ≤ n x
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBRecurrenceShrinkagePointOf (z : JBRecurrenceShrinkageOf E) : E :=
  z.x
noncomputable abbrev JBRecurrenceShrinkageTest0Of (z : JBRecurrenceShrinkageOf E) : Prop :=
  let d := AkraBazziRecurrence.mk (T := z.T) (g := z.g) (a := z.a) (b := z.b) (r := z.r) z.d.n₀ z.d.n₀_gt_zero z.d.a_pos z.d.b_pos z.d.b_lt_one z.d.g_nonneg z.d.g_grows_poly z.d.h_rec z.d.T_gt_zero' z.d.r_lt_n z.d.dist_r_b; ∀ i, d.n₀ ≤ z.n z.x → z.r i (z.n z.x) < z.n z.x
noncomputable abbrev JBRecurrenceShrinkageTest1Of (z : JBRecurrenceShrinkageOf E) : Prop :=
  let d := AkraBazziRecurrence.mk (T := z.T) (g := z.g) (a := z.a) (b := z.b) (r := z.r) z.d.n₀ z.d.n₀_gt_zero z.d.a_pos z.d.b_pos z.d.b_lt_one z.d.g_nonneg z.d.g_grows_poly z.d.h_rec z.d.T_gt_zero' z.d.r_lt_n z.d.dist_r_b; d.n₀ ≤ z.n z.x ∧ 0 < z.T (z.n z.x)
end
end Leanify.Types
