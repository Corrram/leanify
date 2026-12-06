import GapTypes.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel
import Leanify.Denote

/-! # The claims of `article.tex` as the translator states them

Each statement of the translator is compared with the statement written by hand: the two are
the same by definition (`rfl`), so the kernel checks every comparison. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements GapTypes "article.tex"

namespace GapTypes.Stated

/-! ## Properties of a type: an adjective is a class of Mathlib (`sequential`: `SequentialSpace`) -/

example : claim0 = (∀ (X : Type) [TopologicalSpace X] [FirstCountableTopology X],
    SequentialSpace X) := rfl
example : claim1 = (∀ (X : Type) [TopologicalSpace X] [TotallySeparatedSpace X],
    TotallyDisconnectedSpace X) := rfl
example : claim2 = (∀ (X : Type) [TopologicalSpace X] [ExtremallyDisconnected X],
    ExtremallyDisconnected X) := rfl
example : claim3 = (∀ (X : Type) [TopologicalSpace X] [PerfectlyNormalSpace X],
    NormalSpace X) := rfl
example : claim4 = (∀ (X : Type) [TopologicalSpace X] [T4Space X], T3Space X) := rfl
example : claim5 = (∀ (X : Type) [TopologicalSpace X] [T3Space X], T2Space X) := rfl
example : claim6 = (∀ (X : Type) [TopologicalSpace X] [T2Space X], QuasiSober X) := rfl
example : claim7 = (∀ (X : Type) [LinearOrder X] [Finite X], WellFoundedLT X) := rfl

/-! ## Kinds of structure: a noun binds the type with Mathlib's class (`a semiring`: `Semiring`),
and its notation is read on it -/

example : claim8 = (∀ (X : Type) [LinearOrder X] [WellFoundedLT X], WellFoundedLT X) := rfl
example : claim9 = (∀ (R : Type) [Semiring R] (a : R), a + 0 = a) := rfl
example : claim10 = (∀ (R : Type) [CommSemiring R] (a b : R), a * b = b * a) := rfl
example : claim11 = (∀ (K : Type) [Semifield K] (a : K), a * 1 = a) := rfl
example : claim12 = (∀ (R : Type) [NormedCommRing R] (a b : R), a * b = b * a) := rfl
example : claim13 = (∀ (K : Type) [NontriviallyNormedField K], Nontrivial K) := rfl
example : claim14 = (∀ (X : Type) [UniformSpace X] (z : Set X), IsClosed (closure z)) := rfl
example : claim15 = (∀ (X : Type) [CompleteLinearOrder X] (z : Set X), BddAbove z) := rfl
example : claim16 = (∀ (L : Type) [SemilatticeSup L] (a : L), a ≤ a) := rfl
example : claim17 = (∀ (L : Type) [SemilatticeInf L] (a : L), a ≤ a) := rfl
example : claim18 = (∀ (M : Type) [CommMonoidWithZero M] [GCDMonoid M], gcd (0 : M) 0 = 0) := rfl
example : claim19 = (∀ (M : Type) [CommMonoidWithZero M] [GCDMonoid M] (a : M), lcm a 0 = 0) := rfl

/-! ## Properties of subsets and elements, and the connected component of a point -/

example : claim20 = (∀ (X : Type) [TopologicalSpace X] (z : Set X),
    IsPathConnected z → ∃ (s : X), s ∈ z) := rfl
example : claim21 = (∀ (X : Type) [TopologicalSpace X] (z : Set X), IsOpen z → IsGδ z) := rfl
example : claim22 = (∀ (X : Type) [TopologicalSpace X] (z B : Set X), (IsMeagre z ∧ ∀ t ∈ B,
    t ∈ z) → IsMeagre B) := rfl
example : claim23 = (∀ (X : Type) [TopologicalSpace X] (z : Set X),
    IsIrreducible z → ∃ (s : X), s ∈ z) := rfl
example : claim24 = (∀ (X : Type) [TopologicalSpace X] [TotallyDisconnectedSpace X] (z : Set X),
    IsTotallyDisconnected z) := rfl
example : claim25 = (∀ (X : Type) [TopologicalSpace X] (x : X),
    IsClosed (connectedComponent x)) := rfl
example : claim26 = (∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [StarRing A] [CStarRing A]
    [StarModule ℂ A] (a : A), IsSelfAdjoint a → IsStarNormal a) := rfl
example : claim27 = (∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [StarRing A] [CStarRing A]
    [StarModule ℂ A] (a : A), IsSelfAdjoint a → IsSelfAdjoint (star a)) := rfl

/-! ## Maps between two topological spaces -/

example : claim28 = (∀ (X : Type) [TopologicalSpace X] (Y : Type) [TopologicalSpace Y] (f : X → Y), Topology.IsOpenEmbedding f → IsOpenMap f) := rfl
example : claim29 = (∀ (X : Type) [TopologicalSpace X] (Y : Type) [TopologicalSpace Y] (f : X → Y), Topology.IsClosedEmbedding f → IsClosedMap f) := rfl
example : claim30 = (∀ (X : Type) [TopologicalSpace X] (Y : Type) [TopologicalSpace Y] (f : X → Y), Topology.IsQuotientMap f → Function.Surjective f) := rfl
example : claim31 = (∀ (X : Type) [TopologicalSpace X] (Y : Type) [TopologicalSpace Y] (f : X → Y), IsProperMap f → Continuous f) := rfl
example : claim32 = (∀ (X : Type) [TopologicalSpace X] (Y : Type) [TopologicalSpace Y] (f : X → Y), IsProperMap f → IsClosedMap f) := rfl
example : claim33 = (∀ (X : Type) [TopologicalSpace X] (Y : Type) [TopologicalSpace Y] (f : X → Y), Continuous f → IsProperMap f → IsClosedMap f) := rfl
example : claim34 = (∀ (X : Type) [TopologicalSpace X] (Y : Type) [TopologicalSpace Y] (f : X → Y), IsLocalHomeomorph f → Continuous f) := rfl
example : claim35 = (∀ (X : Type) [TopologicalSpace X] (Y : Type) [TopologicalSpace Y] (f : X → Y), IsLocalHomeomorph f → IsOpenMap f) := rfl

end GapTypes.Stated
