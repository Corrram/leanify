import TypeKinds.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel
import Leanify.Denote

/-! # The claims of `article.tex` as the translator states them

`#leanify_statements` writes every claim of the article as a Lean statement
(`Leanify.Translate`). Each is compared here with the statement written by hand: the two are
the same by definition (`rfl`), so the kernel checks every comparison. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements TypeKinds "article.tex"

namespace TypeKinds.Stated
open Leanify.Types

/-! ## Rings and fields: a noun binds the type with Mathlib's classes (`a principal ideal domain`:
`CommRing`, `IsDomain`, `IsPrincipalIdealRing`); said of a type that a sentence has bound, it
states the properties that the binder has not stated -/

example : claim0 = (∀ (K : Type) [Field K], IsDomain K) := rfl
example : claim1 = (∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R],
    UniqueFactorizationMonoid R) := rfl
example : claim2 = (∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R], IsNoetherianRing R) :=
    rfl
example : claim3 = (∀ (R : Type) [CommRing R] [IsDomain R], IsReduced R) := rfl
example : claim4 = (∀ (R : Type) [EuclideanDomain R], ∃ (_ : IsDomain R), IsPrincipalIdealRing R) := rfl
example : claim5 = (∀ (D : Type) [DivisionRing D], IsDomain D) := rfl
example : claim6 = (∀ (K : Type) [Field K] [IsAlgClosed K], Infinite K) := rfl
example : claim7 = (∀ (K : Type) [Field K] [CharZero K], PerfectField K) := rfl
example : claim8 = (∀ (K : Type) [Field K] [NumberField K], CharZero K) := rfl
example : claim9 = (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K], CharZero K) := rfl
example : claim10 = (∀ (R : Type) [CommRing R] [IsDomain R] [IsDedekindDomain R], IsNoetherianRing R) := rfl
example : claim11 = (∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R], IsLocalRing R) := rfl
example : claim12 = (∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R],
    IsPrincipalIdealRing R) := rfl
example : claim13 = (∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R], ValuationRing R) :=
    rfl
example : claim14 = (∀ (R : Type) [CommRing R] [IsDomain R] [ValuationRing R], IsBezout R) := rfl
example : claim15 = (∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsRegularLocalRing R],
    IsNoetherianRing R) := rfl

/-! ## Groups: `abelian` of a group is the statement about its multiplication -/

example : claim16 = (∀ (G : Type) [Group G] [IsCyclic G] (s t : G), s * t = t * s) := rfl
example : claim17 = (∀ (G : Type) [Group G] [Group.IsNilpotent G], Group.IsSolvable G) := rfl
example : claim18 = (∀ (G : Type) [CommGroup G], Group.IsNilpotent G) := rfl
example : claim19 = (∀ (G : Type) [Group G] [Finite G], Group.FG G) := rfl
example : claim20 = (∀ (G : Type) [Group G], (∀ (s t : G), s * t = t * s) → Group.IsSolvable G) := rfl
example : claim21 = (∀ (G : Type) [Group G] [Nontrivial G], Nonempty G) := rfl

/-! ## Topological spaces: an adjective is a class of Mathlib (`Polish`: `PolishSpace`), also
with a formula in it (`$\sigma$-compact`) -/

example : claim22 = (∀ (X : Type) [TopologicalSpace X] [PolishSpace X], TopologicalSpace.SeparableSpace X)
    := rfl
example : claim23 = (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X], NormalSpace X) := rfl
example : claim24 = (∀ (X : Type) [TopologicalSpace X] [SecondCountableTopology X],
    TopologicalSpace.SeparableSpace X) := rfl
example : claim25 = (∀ (X : Type) [TopologicalSpace X] [SigmaCompactSpace X], LindelofSpace X) := rfl
example : claim26 = (∀ (X : Type) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X], RegularSpace X)
    := rfl
example : claim27 = (∀ (X : Type) [TopologicalSpace X] [ParacompactSpace X] [T2Space X], NormalSpace X) := rfl
example : claim28 = (∀ (X : Type) [TopologicalSpace X] [ContractibleSpace X], PathConnectedSpace X) := rfl
example : claim29 = (∀ (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X], PathConnectedSpace X) := rfl
example : claim30 = (∀ (X : Type) [MetricSpace X] [CompactSpace X], ProperSpace X) := rfl
example : claim31 = (∀ (X : Type) [MetricSpace X] [ProperSpace X], LocallyCompactSpace X) := rfl
example : claim32 = (∀ (X : Type) [MetricSpace X] [CompactSpace X], PolishSpace X) := rfl
example : claim33 = (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X], TotallyDisconnectedSpace X) := rfl

/-! ## Topological groups and vector spaces (over the real numbers) -/

example : claim34 = (∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] (f : G → G), (∀ (t :
    G), f t = t⁻¹) → Continuous f) := rfl
example : claim35 = (∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G],
    LocallyCompactSpace G) := rfl
example : claim36 = (∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G], ∃ (_ : IsTopologicalGroup G), CompactSpace G) := rfl
example : claim37 = (∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup
    E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E], ∃ (_ : IsTopologicalAddGroup E), ContinuousSMul ℝ E)
    := rfl
example : claim38 = (∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup
    E] [ContinuousSMul ℝ E] [BarrelledSpace ℝ E] [T2Space E], BarrelledSpace ℝ E) := rfl

/-! ## Normed algebras and C*-algebras: the star `a^*` is Mathlib's `Star.star a` -/

example : claim39 = (∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (a b : A), ‖a * b‖ ≤
    ‖a‖ * ‖b‖) := rfl
example : claim40 = (∀ (K : Type) [NormedField K] (A : Type) [NormedRing A] [NormedAlgebra K A]
    [CompleteSpace A] (a b : A), ‖a * b‖ ≤ ‖a‖ * ‖b‖) := rfl
example : claim41 = (∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [StarRing A]
    [CStarRing A] [StarModule ℂ A] (a : A), ‖Star.star a * a‖ = ‖a‖ ^ 2) := rfl
example : claim42 = (∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [StarRing A]
    [CStarRing A] [StarModule ℂ A] (a b : A), Star.star (a * b) = Star.star b * Star.star a) := rfl
example : claim43 = (∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [StarRing A]
    [CStarRing A] [StarModule ℂ A] (a : A), Star.star (Star.star a) = a) := rfl
example : claim44 = (∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [StarRing A]
    [CStarRing A] [StarModule ℂ A], CompleteSpace A) := rfl

/-! ## Lie algebras: `[x,y]` is the bracket `⁅x, y⁆`, and `abelian` of a Lie algebra says that
every bracket is `0` -/

example : claim45 = (∀ (K : Type) [Field K] (L : Type) [LieRing L] [LieAlgebra K L] (x : L), ⁅x, x⁆ = 0) :=
    rfl
example : claim46 = (∀ (K : Type) [Field K] (L : Type) [LieRing L] [LieAlgebra K L] (x y : L), ⁅x, y⁆ = -⁅y,
    x⁆) := rfl
example : claim47 = (∀ (K : Type) [Field K] (L : Type) [LieRing L] [LieAlgebra K L], (∀ (t p : L), ⁅t, p⁆ =
    0) → ∀ (t p : L), ⁅t, p⁆ = 0) := rfl
example : claim48 = (∀ (L : Type) [LieRing L], (∀ (s t : L), ⁅s, t⁆ = 0) → ∀ (s t : L), ⁅s, t⁆ = 0) := rfl

/-! ## Lattices: the join and the meet; a noun whose structure the type has says nothing more -/

example : claim49 = (∀ (L : Type) [Lattice L] (a b : L), a ⊔ b = b ⊔ a) := rfl
example : claim50 = (∀ (L : Type) [Lattice L] (a b : L), a ⊓ b = b ⊓ a) := rfl
example : claim51 = (∀ (L : Type) [DistribLattice L], IsModularLattice L) := rfl
example : claim52 = (True) := rfl

/-! ## Measurable spaces -/

example : claim53 = (∀ (X : Type) [MeasurableSpace X] (s : Set X), MeasurableSet s → MeasurableSet sᶜ) := rfl
example : claim54 = (∀ (X : Type) [MeasurableSpace X] (s : Set X), MeasurableSet s → ∀ (t : Set X),
    MeasurableSet t → MeasurableSet (s ∪ t)) := rfl

/-! ## Modules over a ring that the article binds -/

example : claim55 = (∀ (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M],
    Module.Projective R M) := rfl
example : claim56 = (∀ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] [Module.Projective R
    M], Module.Flat R M) := rfl

/-! ## Sets -/

example : claim57 = (∀ (X : Type) [Finite X], Countable X) := rfl
example : claim58 = (∀ (X : Type) [Uncountable X], Infinite X) := rfl

/-! ## The join and the meet as notation: `a\vee b`, `a\wedge b` (`\sqcup`, `\sqcap`) between two
elements of a lattice; between two real numbers, the larger and the smaller -/

example : claim59 = (∀ (L : Type) [Lattice L] (a b : L), a ≤ b → a ⊔ b = b) := rfl
example : claim60 = (∀ (L : Type) [DistribLattice L] (a b c : L), a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c) := rfl
example : claim61 = (∀ (L : Type) [Lattice L] (a b : L), a ⊓ b ≤ a ⊔ b) := rfl
example : claim62 = (∀ (s t : ℝ), min s t ≤ t) := rfl
example : claim63 = (∀ (s t : ℝ), max s t = max t s) := rfl

/-! ## An adjective of a type after `is`, where the word is not said of the set of its elements -/

example : claim64 = (∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X], ConnectedSpace X) := rfl

end TypeKinds.Stated
