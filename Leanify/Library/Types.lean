import Leanify.Library.Core
import Leanify.Library.Build
import Leanify.Library.Numbers

/-! # Vocabulary: types with structure

A sentence binds a *type* with the classes of Mathlib that its noun names, and the elements
of the type are of it:

    Let $G$ be a group and let $g,h\in G$. Then $(gh)^{-1}=h^{-1}g^{-1}$.

is the statement `∀ (G : Type) [Group G] (g h : G), (g * h)⁻¹ = h⁻¹ * g⁻¹`, about every
group. The classes are found by Lean where the claim is stated (`Leanify.Translate`); the
table of classes below says, without Mathlib, which notation a type has.

* nouns of types: `set`, `monoid`, `group`, `abelian group`, `ring`, `commutative ring`,
  `field`, `topological space`, `metric space`; with the adjectives `nonempty`, `finite`,
  `infinite`, `compact`, `Hausdorff`, `connected`, `discrete`, `complete`
  (`Let $X$ be a compact Hausdorff space`);
* elements and subsets: `$g\in G$`, `element of $G$`, `point of $X$`, `subset of $X$`,
  `open`/`closed`/`compact`/`dense subset of $X$`;
* notation on the elements: `gh`, `g^{-1}`, `g^n`, `1` in a monoid or a group; `x+y`, `x-y`,
  `-x`, `0` in a ring; `d(x,y)` in a metric space;
* adjectives of subsets of a space: `open`, `closed`, `compact`, `dense`; notions `closure of
  $A$`, `interior of $A$`;
* normed spaces and ordered sets: `normed space`, `Banach space`, `inner product space`,
  `Hilbert space` (over the real numbers) with `\|x\|`, `\langle x,y\rangle`, `cx`, `x+y`,
  `0`; `partially ordered set`, `totally ordered set` with `x\le y`, `upper bound of $A$`,
  `supremum of $A$`, `bounded above`; `monotone` and `linear` maps;
* modules and vector spaces **over a ring or a field that the article binds** (`a vector
  space $V$ over $K$`, `a $K$-vector space`, `an $R$-module $M$`, `a real vector space`): the
  type has `AddCommGroup V` and `Module K V`, a class at two types of the article; `av` of a
  scalar and a vector, linear maps between two over the same ring, `subspace`, `span`,
  `linearly independent`, `basis`, `finite-dimensional`, `\dim V`;
* **maps between two types**, bound with their signature (`$f\colon X\to Y$`, `a map $f$
  from $X$ to $Y$`; into the numbers, `$f\colon X\to\mathbb{R}$`): `injective`,
  `surjective`, `bijective`, `continuous`, `open`, `closed`, `uniformly continuous`; the
  nouns `bijection`, `homeomorphism`, `isometry`, `homomorphism` (of groups, of rings),
  `isomorphism`; `g\circ f`, `f(A)`, `f^{-1}(B)`, `the image of $A$ under $f$`, `the range
  of $f$`, `the kernel of $\varphi$`. The entries about maps have two type parameters, and
  are read between two types when the article reads a map between them;
* **the kinds of structure that Mathlib has as classes**: rings and fields by a property
  (`integral domain`, `principal ideal domain`, `Dedekind domain`, `number field`), properties
  of a group (`cyclic`, `nilpotent`, `solvable`, `finitely generated`), of a topological
  space (`Polish`, `separable`, `normal`, `paracompact`, `$\sigma$-compact`), topological
  groups and vector spaces, normed algebras and `$C^*$-algebras` with the star `a^*`, Lie
  algebras with the bracket `[x,y]`, lattices with `join` and `meet`, measurable spaces. A
  property is a class that is a statement (`prop`), which a binder states as a hypothesis;
  a noun or an adjective said of a type that a sentence has bound (`$R$ is an integral
  domain`, `$R$ is noetherian`) states the properties that the binder has not stated;
* **what the structure of a type is said to be**: `$G$ is abelian`, `$R$ is commutative`, of
  a type with a multiplication: `∀ a b, a * b = b * a` (the nouns `abelian group` and
  `commutative ring` bind a type with the class);
* **two types in a relation**: `$G$ is isomorphic to $H$` (of two groups, of two rings, of
  two modules or vector spaces over the same scalars), `homeomorphic to`, `isometric to`: a
  statement about the two types, Mathlib's `Nonempty (G ≃* H)`;
* **structures that the article names**: `Let $\tau_1$ and $\tau_2$ be topologies on $X$`
  binds two variables of the type `TopologicalSpace X`. What is said then names the one it
  means: `$U$ is $\tau_1$-open`, `$U$ is open in $\tau_1$`, `$\tau_1$ is finer than $\tau_2$`,
  `the closure of $A$ in $\tau_1$`. A topology that a noun binds with the type
  (`Let $X$ be a topological space`) has no name, and `$U$ is open` is about it.

An article adds to these entries: a definition of its own about a type that it binds
(`An element $g\in G$ is called central if …`, `A ring $R$ is called reduced if …`) is read
at every type with the same structures (`Tm.globAt`, `Compile.addKindNotion`), and an
adjective of types that is a property (`Hausdorff`, `connected`, `finite`, `complete`) is
said of a type after `is` too (`Every compact metric space is complete.`).

The Lean meanings are in `Leanify/Library/TypesModel.lean`: Mathlib's own notions, each
with the classes it needs. -/

namespace Leanify.Types
open Build Core

/-- The type that an entry is written for. -/
abbrev P : Ty := .par 0
/-- Sets of its elements. -/
abbrev SP : Ty := P ⟶ .prop
/-- A relation between the elements of the type. -/
abbrev RP : Ty := P ⟶ P ⟶ .prop
/-- The other type of an entry written for two types, and the sets of its elements. -/
abbrev Q : Ty := .par 1
abbrev SQ : Ty := Q ⟶ .prop
/-- The maps from the one to the other, which such an entry is about. -/
abbrev PQ : Ty := P ⟶ Q
/-- The complex numbers, as the scalars of a space over them: the field's base type, which
is the one of the field `complex` where an article reads both (`Vocab.sameType`). -/
abbrev C : Ty := .base 0
/-- The sequences of elements of a type: functions of the numbers, meant at the natural
numbers (`x_0, x_1, …`). -/
abbrev SEQ : Ty := .real ⟶ P

/-- The classes, in the order of their indices. -/
def classes : List TyCon := [
  { name := w!"multiplication", lean := w!"Mul" },                                                       -- 0
  { name := w!"one", lean := w!"One", numerals := [1] },                                                 -- 1
  { name := w!"inverse", lean := w!"Inv" },                                                              -- 2
  { name := w!"monoid", lean := w!"Monoid", gives := [0, 1], carried := [.mul] },                                           -- 3
  { name := w!"group", lean := w!"Group", gives := [3, 2], carried := [.mul] },                                             -- 4
  { name := w!"abelian group", lean := w!"CommGroup", gives := [4], carried := [.mul] },                                    -- 5
  { name := w!"addition", lean := w!"Add" },                                                             -- 6
  { name := w!"zero", lean := w!"Zero", numerals := [0] },                                               -- 7
  { name := w!"negation", lean := w!"Neg" },                                                             -- 8
  { name := w!"subtraction", lean := w!"Sub" },                                                          -- 9
  { name := w!"ring", lean := w!"Ring", gives := [3, 6, 7, 8, 9, 23, 24, 191, 192], carried := [.add, .mul] },                              -- 10
  { name := w!"commutative ring", lean := w!"CommRing", gives := [10, 152, 203], carried := [.add, .mul] },                                 -- 11
  { name := w!"field", lean := w!"Field", gives := [11, 2, 48], asProp := some 130, carried := [.add, .mul] },                        -- 12
  { name := w!"topological space", lean := w!"TopologicalSpace" },                                       -- 13
  { name := w!"distance", lean := w!"Dist" },                                                            -- 14
  { name := w!"metric space", lean := w!"MetricSpace", gives := [13, 14, 197, 211] },                              -- 15
  { name := w!"compact", lean := w!"CompactSpace", needs := [13], prop := true },                        -- 16
  { name := w!"Hausdorff", lean := w!"T2Space", needs := [13], prop := true },                           -- 17
  { name := w!"connected", lean := w!"ConnectedSpace", needs := [13], prop := true },                    -- 18
  { name := w!"discrete", lean := w!"DiscreteTopology", needs := [13], prop := true },                   -- 19
  { name := w!"nonempty", lean := w!"Nonempty", prop := true },                                          -- 20
  { name := w!"finite", lean := w!"Finite", prop := true },                                              -- 21
  { name := w!"infinite", lean := w!"Infinite", prop := true },                                          -- 22
  { name := w!"numerals", lean := w!"NatCast", numerals := [2] },                                        -- 23
  { name := w!"additive abelian group", lean := w!"AddCommGroup", gives := [6, 7, 8, 9, 169, 168], carried := [.add] },          -- 24
  { name := w!"norm", lean := w!"Norm" },                                                                -- 25
  { name := w!"normed group", lean := w!"NormedAddCommGroup", gives := [24, 15, 25, 198] },                   -- 26
  { name := w!"normed space", lean := w!"NormedSpace", args := [.real], needs := [26] },                 -- 27
  { name := w!"inner product space", lean := w!"InnerProductSpace", args := [.real], needs := [26], gives := [27] }, -- 28
  { name := w!"complete", lean := w!"CompleteSpace", needs := [15], prop := true },                      -- 29
  { name := w!"order", lean := w!"LE" },                                                                 -- 30
  { name := w!"strict order", lean := w!"LT" },                                                          -- 31
  { name := w!"preorder", lean := w!"Preorder", gives := [30, 31], carried := [.le] },                                     -- 32
  { name := w!"partial order", lean := w!"PartialOrder", gives := [32], carried := [.le] },                                -- 33
  { name := w!"linear order", lean := w!"LinearOrder", gives := [33], carried := [.le] },                                  -- 34
  -- (over another type of the article, `par 1`: the ring or field of the scalars)
  { name := w!"module", lean := w!"Module", args := [.par 1], needs := [24], argNeeds := [10] },         -- 35
  { name := w!"finite-dimensional", lean := w!"Module.Finite", args := [.par 1], needs := [35], argNeeds := [10], prop := true }, -- 36
  -- (an algebra over a commutative ring or a field of the article: a ring with the scalars)
  { name := w!"algebra", lean := w!"Algebra", args := [.par 1], needs := [10], argNeeds := [11], gives := [35] }, -- 37
  -- (the scalars of a normed or an inner product space over them: the complex numbers)
  { name := w!"real or complex numbers", lean := w!"RCLike", gives := [39] },                            -- 38
  { name := w!"normed field", lean := w!"NormedField", gives := [12, 15] },                              -- 39
  { name := w!"normed space", lean := w!"NormedSpace", args := [.par 1], needs := [26], argNeeds := [39], gives := [35] }, -- 40
  { name := w!"inner product space", lean := w!"InnerProductSpace", args := [.par 1], needs := [26], argNeeds := [38], gives := [40] }, -- 41
  -- (properties of a group)
  { name := w!"finitely generated", lean := w!"Group.FG", needs := [4], prop := true },                  -- 42
  { name := w!"cyclic", lean := w!"IsCyclic", needs := [4], prop := true },                              -- 43
  { name := w!"simple", lean := w!"IsSimpleGroup", needs := [4], prop := true },                         -- 44
  { name := w!"nilpotent", lean := w!"Group.IsNilpotent", needs := [4], prop := true },                  -- 45
  { name := w!"solvable", lean := w!"Group.IsSolvable", needs := [4], prop := true },                    -- 46
  { name := w!"finitely presented", lean := w!"Group.IsFinitelyPresented", needs := [4], prop := true }, -- 47
  -- (properties of a ring and of a field, and rings with more structure)
  { name := w!"domain", lean := w!"IsDomain", needs := [10], prop := true },                             -- 48
  { name := w!"local", lean := w!"IsLocalRing", needs := [10], prop := true },                           -- 49
  { name := w!"noetherian", lean := w!"IsNoetherianRing", needs := [10], prop := true },                 -- 50
  { name := w!"artinian", lean := w!"IsArtinianRing", needs := [10], prop := true },                     -- 51
  { name := w!"principal ideal ring", lean := w!"IsPrincipalIdealRing", needs := [10], prop := true },   -- 52
  { name := w!"unique factorization", lean := w!"UniqueFactorizationMonoid", needs := [11], prop := true }, -- 53
  { name := w!"reduced", lean := w!"IsReduced", needs := [10], prop := true },                           -- 54
  { name := w!"division ring", lean := w!"DivisionRing", gives := [10, 2, 48] },                             -- 55
  { name := w!"algebraically closed", lean := w!"IsAlgClosed", needs := [12], prop := true },            -- 56
  { name := w!"perfect", lean := w!"PerfectField", needs := [12], prop := true },                        -- 57
  { name := w!"characteristic zero", lean := w!"CharZero", needs := [10], prop := true },                -- 58
  { name := w!"euclidean domain", lean := w!"EuclideanDomain", gives := [11, 48] },                          -- 59
  { name := w!"simple", lean := w!"IsSimpleRing", needs := [10], prop := true },                         -- 60
  { name := w!"semisimple", lean := w!"IsSemisimpleRing", needs := [10], prop := true },                 -- 61
  -- (properties of a topological space)
  { name := w!"locally compact", lean := w!"LocallyCompactSpace", needs := [13], prop := true },         -- 62
  { name := w!"second countable", lean := w!"SecondCountableTopology", needs := [13], prop := true },    -- 63
  { name := w!"first countable", lean := w!"FirstCountableTopology", needs := [13], prop := true },      -- 64
  { name := w!"separable", lean := w!"TopologicalSpace.SeparableSpace", needs := [13], prop := true },   -- 65
  { name := w!"normal", lean := w!"NormalSpace", needs := [13], prop := true },                          -- 66
  { name := w!"regular", lean := w!"RegularSpace", needs := [13], prop := true },                        -- 67
  { name := w!"T1", lean := w!"T1Space", needs := [13], prop := true },                                  -- 68
  { name := w!"totally disconnected", lean := w!"TotallyDisconnectedSpace", needs := [13], prop := true }, -- 69
  { name := w!"path-connected", lean := w!"PathConnectedSpace", needs := [13], prop := true },           -- 70
  { name := w!"locally connected", lean := w!"LocallyConnectedSpace", needs := [13], prop := true },     -- 71
  { name := w!"Polish", lean := w!"PolishSpace", needs := [13], prop := true },                          -- 72
  { name := w!"metrizable", lean := w!"TopologicalSpace.MetrizableSpace", needs := [13], prop := true }, -- 73
  { name := w!"Baire", lean := w!"BaireSpace", needs := [13], prop := true },                            -- 74
  { name := w!"sigma-compact", lean := w!"SigmaCompactSpace", needs := [13], prop := true },             -- 75
  { name := w!"Lindelof", lean := w!"LindelofSpace", needs := [13], prop := true },                      -- 76
  -- (properties of a metric space)
  { name := w!"proper", lean := w!"ProperSpace", needs := [15], prop := true },                          -- 77
  { name := w!"bounded", lean := w!"BoundedSpace", needs := [15], prop := true },                        -- 78
  -- (more structures)
  { name := w!"semigroup", lean := w!"Semigroup", gives := [0], carried := [.mul] },                                        -- 79
  { name := w!"commutative monoid", lean := w!"CommMonoid", gives := [3], carried := [.mul] },                              -- 80
  { name := w!"lattice", lean := w!"Lattice", gives := [33, 149, 150] },                                           -- 81
  { name := w!"distributive lattice", lean := w!"DistribLattice", gives := [81] },                       -- 82
  { name := w!"complete lattice", lean := w!"CompleteLattice", gives := [81, 195] },                          -- 83
  { name := w!"boolean algebra", lean := w!"BooleanAlgebra", gives := [82, 129] },                            -- 84
  { name := w!"measurable space", lean := w!"MeasurableSpace" },                                         -- 85
  { name := w!"topological group", lean := w!"IsTopologicalGroup", needs := [13, 4], prop := true },     -- 86
  { name := w!"topological ring", lean := w!"IsTopologicalRing", needs := [13, 10], prop := true },      -- 87
  { name := w!"topological additive group", lean := w!"IsTopologicalAddGroup", needs := [13, 24], prop := true }, -- 88
  -- (topological vector spaces, over the real numbers)
  { name := w!"continuous scalar multiplication", lean := w!"ContinuousSMul", args := [.real], needs := [13, 35], prop := true }, -- 89
  { name := w!"locally convex", lean := w!"LocallyConvexSpace", args := [.real], needs := [13, 35], prop := true }, -- 90
  -- (normed rings and algebras, and what a C*-algebra is made of)
  { name := w!"normed ring", lean := w!"NormedRing", gives := [10, 26, 199, 209] },                                -- 91
  { name := w!"normed algebra", lean := w!"NormedAlgebra", args := [.par 1], needs := [91], argNeeds := [39], gives := [37, 40] }, -- 92
  { name := w!"star ring", lean := w!"StarRing", needs := [10], gives := [324] },                                        -- 93
  { name := w!"C*-ring", lean := w!"CStarRing", needs := [91, 93], prop := true },                       -- 94
  { name := w!"star module", lean := w!"StarModule", args := [.par 1], needs := [93, 35], argNeeds := [38], prop := true }, -- 95
  -- (Lie algebras over a commutative ring or a field of the article)
  { name := w!"Lie ring", lean := w!"LieRing", gives := [24] },                                          -- 96
  { name := w!"Lie algebra", lean := w!"LieAlgebra", args := [.par 1], needs := [96], argNeeds := [11], gives := [35] }, -- 97
  { name := w!"nilpotent", lean := w!"LieRing.IsNilpotent", needs := [96], prop := true },               -- 98
  { name := w!"solvable", lean := w!"LieAlgebra.IsSolvable", needs := [96], prop := true },              -- 99
  -- (properties of a module over its scalars)
  { name := w!"free", lean := w!"Module.Free", args := [.par 1], needs := [35], argNeeds := [10], prop := true }, -- 100
  { name := w!"projective", lean := w!"Module.Projective", args := [.par 1], needs := [35], argNeeds := [10], prop := true }, -- 101
  -- (more properties: of a topological vector space, of a field and of a commutative ring)
  { name := w!"barrelled", lean := w!"BarrelledSpace", args := [.real], needs := [13, 35], prop := true }, -- 102
  { name := w!"number field", lean := w!"NumberField", needs := [12], prop := true },                    -- 103
  { name := w!"Dedekind domain", lean := w!"IsDedekindDomain", needs := [11], prop := true },            -- 104
  { name := w!"discrete valuation ring", lean := w!"IsDiscreteValuationRing", needs := [11, 48], prop := true }, -- 105
  { name := w!"valuation ring", lean := w!"ValuationRing", needs := [11, 48], prop := true },            -- 106
  { name := w!"ordered ring", lean := w!"IsStrictOrderedRing", needs := [10, 33], prop := true },        -- 107
  -- (of a topological space)
  { name := w!"paracompact", lean := w!"ParacompactSpace", needs := [13], prop := true },                -- 108
  { name := w!"contractible", lean := w!"ContractibleSpace", needs := [13], prop := true },              -- 109
  { name := w!"simply connected", lean := w!"SimplyConnectedSpace", needs := [13], prop := true },       -- 110
  { name := w!"irreducible", lean := w!"IrreducibleSpace", needs := [13], prop := true },                -- 111
  { name := w!"completely regular", lean := w!"CompletelyRegularSpace", needs := [13], prop := true },   -- 112
  -- (of any type)
  { name := w!"countable", lean := w!"Countable", prop := true },                                        -- 113
  { name := w!"uncountable", lean := w!"Uncountable", prop := true },                                    -- 114
  { name := w!"nontrivial", lean := w!"Nontrivial", prop := true },                                      -- 115
  -- (of a group, of an ordered group, of a ring, of a lattice, of a metric space)
  { name := w!"free", lean := w!"IsFreeGroup", needs := [4], prop := true },                             -- 116
  { name := w!"archimedean", lean := w!"Archimedean", needs := [24, 33], prop := true },                 -- 117
  { name := w!"Bézout ring", lean := w!"IsBezout", needs := [10], prop := true },                        -- 118
  { name := w!"separably closed", lean := w!"IsSepClosed", needs := [12], prop := true },                -- 119
  { name := w!"modular", lean := w!"IsModularLattice", needs := [81], prop := true },                    -- 120
  { name := w!"Jacobson ring", lean := w!"IsJacobsonRing", needs := [11], prop := true },                -- 121
  { name := w!"regular local ring", lean := w!"IsRegularLocalRing", needs := [11], prop := true },       -- 122
  { name := w!"ultrametric", lean := w!"IsUltrametricDist", needs := [14], prop := true },               -- 123
  { name := w!"integrally closed", lean := w!"IsIntegrallyClosed", needs := [11], prop := true },        -- 124
  { name := w!"flat", lean := w!"Module.Flat", args := [.par 1], needs := [35], argNeeds := [11], prop := true }, -- 125
  { name := w!"torsion-free", lean := w!"Module.IsTorsionFree", args := [.par 1], needs := [35], argNeeds := [10], prop := true }, -- 126
  { name := w!"torsion-free", lean := w!"IsMulTorsionFree", needs := [3], prop := true },                -- 127
  { name := w!"densely ordered", lean := w!"DenselyOrdered", needs := [31], prop := true },              -- 128
  { name := w!"Heyting algebra", lean := w!"HeytingAlgebra", gives := [82] },                            -- 129
  -- (a ring that is a field: `Field` as a property, `TyCon.asProp`)
  { name := w!"field", lean := w!"Leanify.Types.IsAField", needs := [10], prop := true },                -- 130
  -- (the separation axiom below `T_1`)
  { name := w!"T0", lean := w!"T0Space", needs := [13], prop := true },                                  -- 131
  -- (a type whose elements are objects of another type: a set of objects as a domain)
  { name := w!"domain", lean := w!"Leanify.Types.Incl", args := [.par 1] },                              -- 132
  -- (the product of two types: a type with two projections and a pairing)
  { name := w!"product", lean := w!"Leanify.Types.Pairs", args := [.par 1, .par 2] },                   -- 133
  -- (more properties of a topological space, and of an ordered set: mathlib-gap/ledger.tsv)
  { name := w!"sequential", lean := w!"SequentialSpace", needs := [13], prop := true },                  -- 134
  { name := w!"totally separated", lean := w!"TotallySeparatedSpace", needs := [13], prop := true },     -- 135
  { name := w!"extremally disconnected", lean := w!"ExtremallyDisconnected", needs := [13], prop := true }, -- 136
  { name := w!"perfectly normal", lean := w!"PerfectlyNormalSpace", needs := [13], prop := true },       -- 137
  { name := w!"T3", lean := w!"T3Space", needs := [13], prop := true },                                  -- 138
  { name := w!"T4", lean := w!"T4Space", needs := [13], prop := true },                                  -- 139
  { name := w!"quasi-sober", lean := w!"QuasiSober", needs := [13], prop := true },                      -- 140
  { name := w!"well-founded", lean := w!"WellFoundedLT", needs := [31], prop := true },                  -- 141
  -- (more structures)
  { name := w!"semiring", lean := w!"Semiring", gives := [3, 6, 7, 23, 188, 189], carried := [.add, .mul] },        -- 142
  { name := w!"commutative semiring", lean := w!"CommSemiring", gives := [142, 80], carried := [.add, .mul] }, -- 143
  { name := w!"uniform space", lean := w!"UniformSpace", gives := [13] },                                -- 144
  { name := w!"nontrivially normed field", lean := w!"NontriviallyNormedField", gives := [39] },          -- 145
  { name := w!"complete linear order", lean := w!"CompleteLinearOrder", gives := [34, 83] },             -- 146
  -- (no noun names it yet: `boolean ring` would win over an article's own `boolean`, tests/TypeDefs)
  { name := w!"boolean ring", lean := w!"BooleanRing", gives := [10], carried := [.add, .mul] },          -- 147
  { name := w!"semifield", lean := w!"Semifield", gives := [143, 2], carried := [.add, .mul] },           -- 148
  { name := w!"join-semilattice", lean := w!"SemilatticeSup", gives := [33] },                           -- 149
  { name := w!"meet-semilattice", lean := w!"SemilatticeInf", gives := [33] },                           -- 150
  { name := w!"normed commutative ring", lean := w!"NormedCommRing", gives := [91, 11] },                -- 151
  { name := w!"commutative monoid with zero", lean := w!"CommMonoidWithZero", gives := [80, 7] },        -- 152
  { name := w!"GCD monoid", lean := w!"GCDMonoid", needs := [152] },                                    -- 153
  -- (batch 2 of mathlib-gap/ledger.tsv)
  { name := w!"noetherian module", lean := w!"IsNoetherian", args := [.par 1], needs := [35], argNeeds := [10], prop := true }, -- 154
  { name := w!"artinian module", lean := w!"IsArtinian", args := [.par 1], needs := [35], argNeeds := [10], prop := true },     -- 155
  { name := w!"empty", lean := w!"IsEmpty", prop := true },                                              -- 156
  { name := w!"standard Borel", lean := w!"StandardBorelSpace", needs := [85], prop := true },           -- 157
  { name := w!"Borel", lean := w!"BorelSpace", needs := [13, 85], prop := true },                        -- 158
  { name := w!"topological monoid", lean := w!"ContinuousMul", needs := [13, 0], prop := true },       -- 159
  -- (batch 5)
  { name := w!"without zero divisors", lean := w!"NoZeroDivisors", needs := [0, 7], prop := true },     -- 160
  { name := w!"without maximal elements", lean := w!"NoMaxOrder", needs := [31], prop := true },        -- 161
  { name := w!"without minimal elements", lean := w!"NoMinOrder", needs := [31], prop := true },        -- 162
  { name := w!"order-closed", lean := w!"OrderClosedTopology", needs := [13, 32], prop := true },      -- 163
  { name := w!"directed", lean := w!"IsDirectedOrder", needs := [30], prop := true },
  { name := w!"successor order", lean := w!"SuccOrder", needs := [32] },                                -- 165
  { name := w!"predecessor order", lean := w!"PredOrder", needs := [32] },                              -- 166
  { name := w!"additive monoid", lean := w!"AddMonoid", gives := [6, 7], carried := [.add] },           -- 167
  { name := w!"additive group", lean := w!"AddGroup", gives := [167, 8, 9], carried := [.add] },        -- 168
  { name := w!"additive commutative monoid", lean := w!"AddCommMonoid", gives := [167], carried := [.add] },
  { name := w!"ordered semiring", lean := w!"IsOrderedRing", needs := [142, 33], prop := true },       -- 170
  { name := w!"ordered additive monoid", lean := w!"IsOrderedAddMonoid", needs := [169, 33], prop := true },
  { name := w!"topological additive monoid", lean := w!"ContinuousAdd", needs := [13, 6], prop := true }, -- 172
  { name := w!"topological semiring", lean := w!"IsTopologicalSemiring", needs := [13, 142], prop := true }, -- 173
  { name := w!"ordered monoid", lean := w!"IsOrderedMonoid", needs := [80, 33], prop := true },          -- 174
  { name := w!"ordered cancellative additive monoid", lean := w!"IsOrderedCancelAddMonoid", needs := [169, 33], prop := true }, -- 175
  { name := w!"uniform additive group", lean := w!"IsUniformAddGroup", needs := [144, 168], prop := true }, -- 176
  { name := w!"uniform group", lean := w!"IsUniformGroup", needs := [144, 4], prop := true }, -- 177
  { name := w!"group action", lean := w!"MulAction", args := [.par 1], argNeeds := [4] }, -- 178
  { name := w!"affine space", lean := w!"AddTorsor", args := [.par 1], argNeeds := [168] }, -- 179
  { name := w!"polynomial", lean := w!"Polynomial", needs := [10] }, -- 180
  { name := w!"simple graph", lean := w!"SimpleGraph" }, -- 181
  { name := w!"finite type", lean := w!"Fintype" }, -- 182
  { name := w!"decidable equality", lean := w!"DecidableEq" }, -- 183
  { name := w!"square matrix", lean := w!"Leanify.Types.SqMatrix", args := [.par 1], argNeeds := [182], pairs := true }, -- 184
  -- (batch 27: structures with a zero, rings without a unit or associativity, bounded orders,
  -- seminormed structures)
  { name := w!"monoid with zero", lean := w!"MonoidWithZero", gives := [3, 7, 213], carried := [.mul] },     -- 185
  { name := w!"group with zero", lean := w!"GroupWithZero", gives := [185, 2], carried := [.mul] },     -- 186
  { name := w!"non-unital non-associative semiring", lean := w!"NonUnitalNonAssocSemiring", gives := [0, 169], carried := [.add, .mul] }, -- 187
  { name := w!"non-unital semiring", lean := w!"NonUnitalSemiring", gives := [187, 79], carried := [.add, .mul] }, -- 188
  { name := w!"non-associative semiring", lean := w!"NonAssocSemiring", gives := [187, 1], carried := [.add, .mul] }, -- 189
  { name := w!"non-unital non-associative ring", lean := w!"NonUnitalNonAssocRing", gives := [187, 24], carried := [.add, .mul] }, -- 190
  { name := w!"non-unital ring", lean := w!"NonUnitalRing", gives := [190, 188], carried := [.add, .mul] }, -- 191
  { name := w!"non-associative ring", lean := w!"NonAssocRing", gives := [190, 189], carried := [.add, .mul] }, -- 192
  { name := w!"least element", lean := w!"OrderBot", needs := [30] },                                   -- 193
  { name := w!"greatest element", lean := w!"OrderTop", needs := [30] },                                -- 194
  { name := w!"bounded order", lean := w!"BoundedOrder", needs := [30], gives := [193, 194] },           -- 195
  { name := w!"extended pseudometric space", lean := w!"PseudoEMetricSpace", gives := [144, 614] },           -- 196
  { name := w!"pseudometric space", lean := w!"PseudoMetricSpace", gives := [196, 14] },                 -- 197
  { name := w!"seminormed group", lean := w!"SeminormedAddCommGroup", gives := [24, 197, 25, 210] },          -- 198
  { name := w!"seminormed ring", lean := w!"SeminormedRing", gives := [10, 198] },                       -- 199
  { name := w!"conditionally complete linear order", lean := w!"ConditionallyCompleteLinearOrder", gives := [34, 207] }, -- 200
  { name := w!"locally finite order", lean := w!"LocallyFiniteOrder", needs := [32] },                   -- 201
  { name := w!"order topology", lean := w!"OrderTopology", needs := [13, 32], prop := true },           -- 202
  { name := w!"commutative monoid with zero", lean := w!"CommMonoidWithZero", gives := [185, 80], carried := [.mul] }, -- 203
  { name := w!"commutative group with zero", lean := w!"CommGroupWithZero", gives := [186, 203], carried := [.mul] },  -- 204
  { name := w!"unital magma", lean := w!"MulOneClass", gives := [0, 1], carried := [.mul] },             -- 205
  { name := w!"additive unital magma", lean := w!"AddZeroClass", gives := [6, 7], carried := [.add] },   -- 206
  -- (batch 29: more classes of Mathlib as nouns of types)
  { name := w!"conditionally complete lattice", lean := w!"ConditionallyCompleteLattice", gives := [81] }, -- 207
  { name := w!"normed division ring", lean := w!"NormedDivisionRing", gives := [55, 91] },               -- 208
  { name := w!"non-unital normed ring", lean := w!"NonUnitalNormedRing", gives := [191, 26] },           -- 209
  { name := w!"seminormed additive group", lean := w!"SeminormedAddGroup", gives := [168, 197, 25] },    -- 210
  { name := w!"extended metric space", lean := w!"EMetricSpace", gives := [196] },                       -- 211
  { name := w!"magma with zero", lean := w!"MulZeroClass", gives := [0, 7], carried := [.mul] },         -- 212
  { name := w!"unital magma with zero", lean := w!"MulZeroOneClass", gives := [205, 212], carried := [.mul] }, -- 213
  { name := w!"division semiring", lean := w!"DivisionSemiring", gives := [142, 186], carried := [.add, .mul] }, -- 214
  { name := w!"additive semigroup", lean := w!"AddSemigroup", gives := [6], carried := [.add] },         -- 215
  { name := w!"additive commutative semigroup", lean := w!"AddCommSemigroup", gives := [215], carried := [.add] }, -- 216
  { name := w!"division monoid", lean := w!"DivisionMonoid", gives := [3, 2], carried := [.mul] },       -- 217
  { name := w!"subtraction monoid", lean := w!"SubtractionMonoid", gives := [167, 8, 9], carried := [.add] }, -- 218
  { name := w!"generalized Boolean algebra", lean := w!"GeneralizedBooleanAlgebra", gives := [82] },     -- 219
  { name := w!"frame", lean := w!"Order.Frame", gives := [83, 129] },                                    -- 220
  { name := w!"co-Heyting algebra", lean := w!"CoheytingAlgebra", gives := [81] },                       -- 221
  { name := w!"omega-complete partial order", lean := w!"OmegaCompletePartialOrder", gives := [33] },    -- 222
  { name := w!"additive monoid with one", lean := w!"AddMonoidWithOne", gives := [167, 1], carried := [.add] }, -- 223
  { name := w!"additive group with one", lean := w!"AddGroupWithOne", gives := [223, 168], carried := [.add] }, -- 224
  { name := w!"floor ring", lean := w!"FloorRing", needs := [10, 34] },                                  -- 225
  { name := w!"floor semiring", lean := w!"FloorSemiring", needs := [142, 33] },                         -- 226
  { name := w!"linearly ordered commutative monoid with zero", lean := w!"LinearOrderedCommMonoidWithZero", gives := [203, 34], carried := [.mul] }, -- 227
  { name := w!"linearly ordered commutative group with zero", lean := w!"LinearOrderedCommGroupWithZero", gives := [227, 204], carried := [.mul] }, -- 228
  { name := w!"star additive monoid", lean := w!"StarAddMonoid", needs := [167] },                       -- 229
  { name := w!"star ordered ring", lean := w!"StarOrderedRing", needs := [188, 33, 93], prop := true },  -- 230
  { name := w!"canonically ordered", lean := w!"CanonicallyOrderedAdd", needs := [6, 30], prop := true }, -- 231
  { name := w!"preregular", lean := w!"R1Space", needs := [13], prop := true },                          -- 232
  { name := w!"pseudometrizable", lean := w!"TopologicalSpace.PseudoMetrizableSpace", needs := [13], prop := true }, -- 233
  { name := w!"compact intervals", lean := w!"CompactIccSpace", needs := [13, 32], prop := true },       -- 234
  { name := w!"coalgebra", lean := w!"Coalgebra", args := [.par 1], needs := [24, 35], argNeeds := [11] }, -- 235
  { name := w!"bialgebra", lean := w!"Bialgebra", args := [.par 1], needs := [10], argNeeds := [11], gives := [37, 235] }] -- 236

/-- The class `c` at the type `t`. -/
def cls (c : Nat) (t : Ty := P) : Ty := .tapp (.tcon c) t
/-- The topologies on the type. -/
abbrev TOP : Ty := cls 13
/-- The polynomials over the type, a ring (Mathlib `Polynomial R`). -/
abbrev POL : Ty := cls 180
/-- The simple graphs on the type (Mathlib `SimpleGraph V`). -/
abbrev GR : Ty := cls 181
/-- The square matrices over the type `par 0`, a ring, with rows and columns indexed by the
type `par 1` (Mathlib `Matrix I I R`). -/
abbrev MAT : Ty := .tapp (.tapp (.tcon 184) Q) P
/-- A class over the real numbers at the type `t`: `NormedSpace ℝ t`. -/
def clsR (c : Nat) (t : Ty := .par 0) : Ty := .tapp (.tapp (.tcon c) .real) t
/-- A class over the type `s` of the article at the type `t`: `Module K V`. -/
def clsOver (c : Nat) (s : Ty) (t : Ty := .par 0) : Ty := .tapp (.tapp (.tcon c) s) t

/-- The class of a product of the types `par 1` and `par 2` at the type `par 0`. -/
def prodCls : Ty := .tapp (.tapp (.tapp (.tcon 133) (.par 1)) (.par 2)) (.par 0)

/-- The constants of types built from types: the kernel of the map of the quotient that
`$G/N$` binds, with the theorem of the model that gives Mathlib's quotient and its map
(`Vocab.constBuilt`). -/
def built : List (Nat × Codes) := [
  (111, w!"Leanify.Types.quotientGroup_built"), (112, w!"Leanify.Types.quotientRing_built"),
  (114, w!"Leanify.Types.subtype_built"),
  (116, w!"Leanify.Types.quotientSetoid_built Leanify.Types.quotientRel_built"),
  (121, w!"Leanify.Types.prod_built"),
  -- (the structures that a subset, a subgroup, a subring and a product have from their types:
  -- what the reading says of the inclusion and of the projections, at Lean's types)
  (31, w!"Leanify.Types.subtype_embedding"), (32, w!"Leanify.Types.subtype_isometry"),
  (38, w!"Leanify.Types.subgroup_incl_hom Leanify.Types.prod_fst_hom Leanify.Types.prod_snd_hom"),
  (39, w!"Leanify.Types.subring_incl_hom Leanify.Types.prod_fst_ringHom Leanify.Types.prod_snd_ringHom"),
  (122, w!"Leanify.Types.prod_topology")]

/-- What a quotient is taken by (`Vocab.constQuot`): a normal subgroup of the group, an
ideal of the commutative ring. -/
def quotientBy : List (Nat × Codes) := [
  (83, w!"normal subgroup"), (90, w!"ideal"), (91, w!"prime ideal"), (92, w!"maximal ideal"),
  (115, w!"equivalence relation")]

/-- The constants that say of a subset that it has a structure, each with the theorem of
the model that says it in Mathlib's terms (`Vocab.constStruct`). -/
def structures : List (Nat × Codes) := [
  (82, w!"Leanify.Types.isSubgroup_iff"), (83, w!"Leanify.Types.isNormalIn_univ"),
  (90, w!"Leanify.Types.isIdealOf_univ"), (91, w!"Leanify.Types.isPrimeIdealOf_univ"),
  (92, w!"Leanify.Types.isMaximalIdealOf_univ"), (94, w!"Leanify.Types.isSubring_iff"),
  (115, w!"Leanify.Types.isEquivalence_iff")]

/-- The constants, in the order of their indices: `(type, TeX name, Lean name, the classes
it needs)`. Each is written for every type `par 0` with those classes. -/
def table1 : List (Ty × Codes × Codes × List Ty) := [
  (P ⟶ P ⟶ P, w!"\\cdot", w!"Leanify.Types.mul", [cls 0]),                                   -- 0
  (P ⟶ P, w!"#^{-1}", w!"Leanify.Types.inv", [cls 2]),                                        -- 1
  (P ⟶ .real ⟶ P, w!"^", w!"Leanify.Types.npow", [cls 3]),                                    -- 2
  (P ⟶ P ⟶ P, w!"+", w!"Leanify.Types.add", [cls 6]),                                        -- 3
  (P ⟶ P, w!"-", w!"Leanify.Types.neg", [cls 8]),                                             -- 4
  (P ⟶ P ⟶ P, w!"-", w!"Leanify.Types.sub", [cls 9]),                                        -- 5
  (SP ⟶ .prop, w!"\\operatorname{Open}", w!"IsOpen", [cls 13]),                               -- 6
  (SP ⟶ .prop, w!"\\operatorname{Closed}", w!"IsClosed", [cls 13]),                           -- 7
  (SP ⟶ .prop, w!"\\operatorname{Compact}", w!"IsCompact", [cls 13]),                         -- 8
  (SP ⟶ .prop, w!"\\operatorname{Dense}", w!"Dense", [cls 13]),                               -- 9
  (SP ⟶ SP, w!"\\operatorname{cl}", w!"closure", [cls 13]),                                   -- 10
  (SP ⟶ SP, w!"\\operatorname{int}", w!"interior", [cls 13]),                                 -- 11
  (TOP ⟶ SP ⟶ .prop, w!"\\operatorname{Open}_{#1}(#2)", w!"Leanify.Types.IsOpenIn", []),       -- 12
  (TOP ⟶ SP ⟶ .prop, w!"\\operatorname{Closed}_{#1}(#2)", w!"Leanify.Types.IsClosedIn", []),   -- 13
  (TOP ⟶ SP ⟶ .prop, w!"\\operatorname{Compact}_{#1}(#2)", w!"Leanify.Types.IsCompactIn", []), -- 14
  (TOP ⟶ SP ⟶ .prop, w!"\\operatorname{Dense}_{#1}(#2)", w!"Leanify.Types.DenseIn", []),       -- 15
  (TOP ⟶ SP ⟶ SP, w!"\\operatorname{cl}_{#1}(#2)", w!"Leanify.Types.closureIn", []),           -- 16
  (TOP ⟶ SP ⟶ SP, w!"\\operatorname{int}_{#1}(#2)", w!"Leanify.Types.interiorIn", []),         -- 17
  (TOP ⟶ TOP ⟶ .prop, w!"#1\\le #2", w!"Leanify.Types.Finer", []),                             -- 18
  (TOP ⟶ .prop, w!"\\operatorname{T_2}", w!"Leanify.Types.HausdorffIn", []),                   -- 19
  (TOP ⟶ .prop, w!"\\operatorname{CompactSpace}", w!"Leanify.Types.CompactIn", []),            -- 20
  (TOP ⟶ .prop, w!"\\operatorname{ConnectedSpace}", w!"Leanify.Types.ConnectedIn", []),        -- 21
  (TOP ⟶ .prop, w!"\\operatorname{Discrete}", w!"Leanify.Types.DiscreteIn", []),               -- 22
  (P ⟶ P ⟶ .real, w!"d(#1,#2)", w!"Leanify.Types.dist", [cls 14]),                            -- 23
  -- (of the maps between two types, `par 0 → par 1`)
  (PQ ⟶ .prop, w!"\\operatorname{Injective}", w!"Function.Injective", []),                   -- 24
  (PQ ⟶ .prop, w!"\\operatorname{Surjective}", w!"Function.Surjective", []),                 -- 25
  (PQ ⟶ .prop, w!"\\operatorname{Bijective}", w!"Function.Bijective", []),                   -- 26
  (PQ ⟶ .prop, w!"\\operatorname{Continuous}", w!"Continuous", [cls 13, cls 13 Q]),          -- 27
  (PQ ⟶ .prop, w!"\\operatorname{OpenMap}", w!"IsOpenMap", [cls 13, cls 13 Q]),              -- 28
  (PQ ⟶ .prop, w!"\\operatorname{ClosedMap}", w!"IsClosedMap", [cls 13, cls 13 Q]),          -- 29
  (PQ ⟶ .prop, w!"\\operatorname{Homeomorph}", w!"IsHomeomorph", [cls 13, cls 13 Q]),        -- 30
  (PQ ⟶ .prop, w!"\\operatorname{Embedding}", w!"Topology.IsEmbedding", [cls 13, cls 13 Q]), -- 31
  (PQ ⟶ .prop, w!"\\operatorname{Isometry}", w!"Leanify.Types.IsIsometry", [cls 15, cls 15 Q]), -- 32
  (PQ ⟶ .prop, w!"\\operatorname{UniformContinuous}", w!"Leanify.Types.IsUniformContinuous", [cls 15, cls 15 Q]), -- 33
  (PQ ⟶ SP ⟶ SQ, w!"#1(#2)", w!"Set.image", []),                                             -- 34
  (PQ ⟶ SQ ⟶ SP, w!"#1^{-1}(#2)", w!"Set.preimage", []),                                     -- 35
  (PQ ⟶ SQ, w!"\\operatorname{range}", w!"Leanify.Types.range", []),                         -- 36
  (PQ ⟶ .prop, w!"\\operatorname{MonoidHom}", w!"Leanify.Types.IsMonoidHom", [cls 3, cls 3 Q]), -- 37
  (PQ ⟶ .prop, w!"\\operatorname{GroupHom}", w!"Leanify.Types.IsGroupHom", [cls 4, cls 4 Q]), -- 38
  (PQ ⟶ .prop, w!"\\operatorname{RingHom}", w!"Leanify.Types.IsRingHom", [cls 10, cls 10 Q]), -- 39
  -- (normed and inner product spaces over the real numbers)
  (P ⟶ .real, w!"\\lVert #\\rVert", w!"Leanify.Types.norm", [cls 25]),                       -- 40
  (.real ⟶ P ⟶ P, w!"\\cdot", w!"Leanify.Types.smul", [cls 26, clsR 27]),                     -- 41
  (P ⟶ P ⟶ .real, w!"\\langle #1,#2\\rangle", w!"Leanify.Types.inner", [cls 26, clsR 28]),  -- 42
  -- (orders)
  (P ⟶ P ⟶ .prop, w!"#1\\le #2", w!"Leanify.Types.le", [cls 30]),                             -- 43
  (P ⟶ P ⟶ .prop, w!"#1<#2", w!"Leanify.Types.lt", [cls 31]),                                  -- 44
  (SP ⟶ SP, w!"\\operatorname{ub}", w!"upperBounds", [cls 30]),                               -- 45
  (SP ⟶ SP, w!"\\operatorname{lb}", w!"lowerBounds", [cls 30]),                               -- 46
  (SP ⟶ P ⟶ .prop, w!"\\operatorname{LUB}", w!"IsLUB", [cls 30]),                             -- 47
  (SP ⟶ P ⟶ .prop, w!"\\operatorname{GLB}", w!"IsGLB", [cls 30]),                             -- 48
  (SP ⟶ P ⟶ .prop, w!"\\operatorname{Greatest}", w!"IsGreatest", [cls 30]),                   -- 49
  (SP ⟶ P ⟶ .prop, w!"\\operatorname{Least}", w!"IsLeast", [cls 30]),                         -- 50
  (SP ⟶ .prop, w!"\\operatorname{BddAbove}", w!"BddAbove", [cls 30]),                         -- 51
  (SP ⟶ .prop, w!"\\operatorname{BddBelow}", w!"BddBelow", [cls 30]),                         -- 52
  (PQ ⟶ .prop, w!"\\operatorname{Monotone}", w!"Monotone", [cls 32, cls 32 Q]),               -- 53
  (PQ ⟶ .prop, w!"\\operatorname{StrictMono}", w!"StrictMono", [cls 32, cls 32 Q]),           -- 54
  (PQ ⟶ .prop, w!"\\operatorname{Antitone}", w!"Antitone", [cls 32, cls 32 Q]),               -- 55
  (PQ ⟶ .prop, w!"\\operatorname{Linear}", w!"Leanify.Types.IsLinear",
    [cls 26, clsR 27, cls 26 Q, clsR 27 Q]),                                                   -- 56
  -- (modules over a ring or field of the article: the scalars are the second type, and for
  -- a map between two modules the third)
  (Q ⟶ P ⟶ P, w!"\\cdot", w!"Leanify.Types.smulOf", [cls 10 Q, cls 24, clsOver 35 Q]),        -- 57
  (PQ ⟶ .prop, w!"\\operatorname{Linear}", w!"Leanify.Types.IsLinearOver",
    [cls 10 (.par 2), cls 24, clsOver 35 (.par 2), cls 24 Q, clsOver 35 (.par 2) Q]),          -- 58
  -- (of the subsets of a module over the ring `par 1`)
  (SP ⟶ .prop, w!"\\operatorname{Subspace}", w!"Leanify.Types.IsSubspace", [cls 10 Q, cls 24, clsOver 35 Q]),      -- 59
  (SP ⟶ SP, w!"\\operatorname{span}", w!"Leanify.Types.spanOf", [cls 10 Q, cls 24, clsOver 35 Q]),                -- 60
  (SP ⟶ .prop, w!"\\operatorname{LinearIndependent}", w!"Leanify.Types.IsLinearIndep", [cls 10 Q, cls 24, clsOver 35 Q]), -- 61
  (SP ⟶ .prop, w!"\\operatorname{Basis}", w!"Leanify.Types.IsBasis", [cls 10 Q, cls 24, clsOver 35 Q]),           -- 62
  (SP ⟶ .real, w!"\\dim", w!"Leanify.Types.dimOf", [cls 10 Q, cls 24, clsOver 35 Q]),                            -- 63
  -- (of two types, `par 0` and `par 1`: a statement about the types themselves)
  (.prop, w!"\\operatorname{Isomorphic}", w!"Leanify.Types.GroupIso", [cls 4, cls 4 Q]),                           -- 64
  (.prop, w!"\\operatorname{Isomorphic}", w!"Leanify.Types.RingIso", [cls 10, cls 10 Q]),                          -- 65
  (.prop, w!"\\operatorname{Homeomorphic}", w!"Leanify.Types.Homeomorphic", [cls 13, cls 13 Q]),                   -- 66
  (.prop, w!"\\operatorname{Isometric}", w!"Leanify.Types.Isometric", [cls 15, cls 15 Q]),                         -- 67
  (.prop, w!"\\operatorname{Isomorphic}", w!"Leanify.Types.LinearIso",
    [cls 10 (.par 2), cls 24, clsOver 35 (.par 2), cls 24 Q, clsOver 35 (.par 2) Q]),                              -- 68
  -- (of the sequences of elements of a type)
  (SEQ ⟶ P ⟶ .prop, w!"#1\\to #2", w!"Leanify.Types.SeqTendsto", [cls 13]),                                       -- 69
  (SEQ ⟶ .prop, w!"\\operatorname{Cauchy}", w!"Leanify.Types.IsCauchySeq", [cls 15]),                             -- 70
  (SEQ ⟶ .prop, w!"\\operatorname{Bounded}", w!"Leanify.Types.SeqBounded", [cls 15]),                             -- 71
  -- (algebras over a commutative ring or a field `par 2` of the article, and their subsets
  -- over `par 1`)
  (PQ ⟶ .prop, w!"\\operatorname{AlgHom}", w!"Leanify.Types.IsAlgHom",
    [cls 11 (.par 2), cls 10, clsOver 37 (.par 2), cls 10 Q, clsOver 37 (.par 2) Q]),                               -- 72
  (SP ⟶ .prop, w!"\\operatorname{Subalgebra}", w!"Leanify.Types.IsSubalgebra", [cls 11 Q, cls 10, clsOver 37 Q]), -- 73
  (.prop, w!"\\operatorname{Isomorphic}", w!"Leanify.Types.AlgIso",
    [cls 11 (.par 2), cls 10, clsOver 37 (.par 2), cls 10 Q, clsOver 37 (.par 2) Q]),                              -- 74
  -- (the inner product of an inner product space over the scalars `par 1`, with values there)
  (P ⟶ P ⟶ Q, w!"\\langle #1,#2\\rangle", w!"Leanify.Types.innerOver", [cls 38 Q, cls 26, clsOver 41 Q]),      -- 75
  -- (the bracket of a Lie algebra; measurable sets and maps; the join and the meet of a lattice)
  (P ⟶ P ⟶ P, w!"[#1,#2]", w!"Leanify.Types.bracket", [cls 96]),                                                    -- 76
  (SP ⟶ .prop, w!"\\operatorname{Measurable}", w!"MeasurableSet", [cls 85]),                                       -- 77
  (PQ ⟶ .prop, w!"\\operatorname{Measurable}", w!"Measurable", [cls 85, cls 85 Q]),                                -- 78
  (P ⟶ P ⟶ P, w!"#1\\vee #2", w!"Leanify.Types.sup", [cls 81]),                                                    -- 79
  (P ⟶ P ⟶ P, w!"#1\\wedge #2", w!"Leanify.Types.inf", [cls 81]),                                                  -- 80
  -- (the star of a ring with one: the adjoint in a C*-algebra)
  (P ⟶ P, w!"#^{*}", w!"Leanify.Types.star", [cls 10, cls 93]),                                                    -- 81
  -- (of the subsets of a group, and of its elements)
  (SP ⟶ .prop, w!"\\operatorname{Subgroup}", w!"Leanify.Types.IsSubgroup", [cls 4]),                              -- 82
  (SP ⟶ SP ⟶ .prop, w!"#2\\trianglelefteq #1", w!"Leanify.Types.IsNormalIn", [cls 4]),                            -- 83
  (SP ⟶ SP, w!"Z(#)", w!"Leanify.Types.centerOf", [cls 0]),                                                        -- 84
  (SP ⟶ .real, w!"\\lvert #\\rvert", w!"Leanify.Types.cardOf", []),                                                -- 85
  (P ⟶ .real, w!"\\operatorname{ord}", w!"Leanify.Types.orderOfElt", [cls 3]),                                     -- 86
  (SP ⟶ SP ⟶ .real, w!"[#1:#2]", w!"Leanify.Types.indexIn", [cls 4]),                                              -- 87
  (SP ⟶ SP, w!"\\langle #\\rangle", w!"Leanify.Types.generatedBy", [cls 4]),                                       -- 88
  (P ⟶ P ⟶ P, w!"[#1,#2]", w!"Leanify.Types.commutatorOf", [cls 4]),                                               -- 89
  -- (of the subsets of a ring, and of its elements)
  (SP ⟶ SP ⟶ .prop, w!"\\operatorname{Ideal}_{#1}(#2)", w!"Leanify.Types.IsIdealOf", [cls 10]),                   -- 90
  (SP ⟶ SP ⟶ .prop, w!"\\operatorname{PrimeIdeal}_{#1}(#2)", w!"Leanify.Types.IsPrimeIdealOf", [cls 11]),         -- 91
  (SP ⟶ SP ⟶ .prop, w!"\\operatorname{MaximalIdeal}_{#1}(#2)", w!"Leanify.Types.IsMaximalIdealOf", [cls 11]),     -- 92
  (SP ⟶ SP, w!"(#)", w!"Leanify.Types.idealOf", [cls 11]),                                                         -- 93
  (SP ⟶ .prop, w!"\\operatorname{Subring}", w!"Leanify.Types.IsSubring", [cls 10]),                               -- 94
  (P ⟶ .prop, w!"\\operatorname{Unit}", w!"Leanify.Types.IsUnitOf", [cls 3]),                                     -- 95
  (P ⟶ .prop, w!"\\operatorname{Nilpotent}", w!"Leanify.Types.IsNilpotentOf", [cls 10]),                          -- 96
  (P ⟶ .prop, w!"\\operatorname{Irreducible}", w!"Leanify.Types.IsIrreducibleOf", [cls 3]),                       -- 97
  (P ⟶ .prop, w!"\\operatorname{Prime}", w!"Leanify.Types.IsPrimeOf", [cls 11]),                                  -- 98
  (SP ⟶ P ⟶ .prop, w!"\\operatorname{Unit}_{#1}(#2)", w!"Leanify.Types.IsUnitIn", [cls 3]),                       -- 99
  (SP ⟶ .prop, w!"\\operatorname{Cyclic}", w!"Leanify.Types.IsCyclicSet", [cls 4]),                               -- 100
  (SP ⟶ .prop, w!"\\operatorname{Finite}", w!"Leanify.Types.IsFiniteSet", []),                                    -- 101
  (PQ ⟶ SP, w!"\\ker", w!"Leanify.Types.kerOf", [cls 4, cls 4 Q]),                                                 -- 102
  (PQ ⟶ SP, w!"\\ker", w!"Leanify.Types.kerZero", [cls 24, cls 24 Q]),                                            -- 103
  -- (the characteristic of a ring: a number of the type itself, which no argument names)
  (.real, w!"\\operatorname{char}", w!"Leanify.Types.charOf", [cls 10]),                                           -- 104
  (SP ⟶ .prop, w!"\\operatorname{Orthonormal}", w!"Leanify.Types.IsOrthonormalSet", [cls 26, clsR 28]),           -- 105
  (PQ ⟶ .prop, w!"\\operatorname{Lipschitz}", w!"Leanify.Types.IsLipschitz", [cls 15, cls 15 Q]),                 -- 106
  (PQ ⟶ .prop, w!"\\operatorname{Contraction}", w!"Leanify.Types.IsContraction", [cls 15, cls 15 Q]),            -- 107
  (SP ⟶ .real, w!"\\operatorname{char}", w!"Leanify.Types.charOn", [cls 10]),                                      -- 108
  (SP ⟶ SP ⟶ SP, w!"+", w!"Leanify.Types.setAdd", [cls 6]),                                                        -- 109
  (SP ⟶ SP ⟶ SP, w!"\\cdot", w!"Leanify.Types.setMul", [cls 0]),                                                   -- 110
  (PQ ⟶ SP, w!"\\ker", w!"Leanify.Types.quotKer", [cls 4, cls 4 Q]),                                              -- 111
  (PQ ⟶ SP, w!"\\ker", w!"Leanify.Types.quotKerZero", [cls 11, cls 11 Q]),                                        -- 112
  -- (a set of objects as a domain: the inclusion of the domain, and that it is the domain of the set)
  (PQ, w!"\\iota", w!"Leanify.Types.inclOf", [clsOver 132 Q]),                                                    -- 113
  (PQ ⟶ SQ ⟶ .prop, w!"\\operatorname{Domain}", w!"Leanify.Types.IsDomainOf", []),                               -- 114
  -- (relations between the elements of a type: an equivalence relation, and the relation of
  -- a map, by which the reading of a quotient says what the quotient is taken by)
  (RP ⟶ .prop, w!"\\operatorname{Equivalence}", w!"Equivalence", []),                                            -- 115
  (PQ ⟶ RP, w!"\\ker_{\\sim}", w!"Leanify.Types.relKer", []),                                                    -- 116
  (RP ⟶ RP, w!"\\operatorname{rel}", w!"Leanify.Types.relOf", []),                                               -- 117
  -- (the product of the types `par 1` and `par 2`, the type `par 0`: its projections, the
  -- pair of two objects, and that the three make the type the product)
  (P ⟶ .par 1, w!"\\pi_1", w!"Leanify.Types.fstOf", [prodCls]),                                                  -- 118
  (P ⟶ .par 2, w!"\\pi_2", w!"Leanify.Types.sndOf", [prodCls]),                                                  -- 119
  (.par 1 ⟶ .par 2 ⟶ P, w!"(#1,#2)", w!"Leanify.Types.pairOf", [prodCls]),                                        -- 120
  ((P ⟶ .par 1) ⟶ (P ⟶ .par 2) ⟶ (.par 1 ⟶ .par 2 ⟶ P) ⟶ .prop, w!"\\operatorname{Product}",
    w!"Leanify.Types.IsProductOf", []),                                                                           -- 121
  -- (the topology of a product: the coarsest for which the two projections are continuous)
  ((P ⟶ .par 1) ⟶ (P ⟶ .par 2) ⟶ .prop, w!"\\operatorname{ProductTopology}",
    w!"Leanify.Types.IsProdTopology", [cls 13, cls 13 (.par 1), cls 13 (.par 2)]),                                -- 122
  -- (a relation that is an order)
  (RP ⟶ .prop, w!"\\operatorname{Preorder}", w!"Leanify.Types.IsPreorderRel", []),                               -- 123
  (RP ⟶ .prop, w!"\\operatorname{PartialOrder}", w!"Leanify.Types.IsPartialOrderRel", []),                       -- 124
  (RP ⟶ .prop, w!"\\operatorname{LinearOrder}", w!"Leanify.Types.IsLinearOrderRel", []),                         -- 125
  (RP ⟶ .prop, w!"\\operatorname{StrictOrder}", w!"Leanify.Types.IsStrictOrderRel", []),                        -- 126
  -- (the sum and the product of real numbers over the elements of a finite set)
  (SP ⟶ (P ⟶ .real) ⟶ .real, w!"\\sum_{#1}#2", w!"Leanify.Types.sumOver", []),                                  -- 127
  (SP ⟶ (P ⟶ .real) ⟶ .real, w!"\\prod_{#1}#2", w!"Leanify.Types.prodOver", []),                               -- 128
  -- (more properties of the subsets of a topological space, and the component of a point)
  (SP ⟶ .prop, w!"\\operatorname{PathConnected}", w!"IsPathConnected", [cls 13]),                                -- 129
  (SP ⟶ .prop, w!"\\operatorname{G_\\delta}", w!"IsGδ", [cls 13]),                                                -- 130
  (SP ⟶ .prop, w!"\\operatorname{Meagre}", w!"IsMeagre", [cls 13]),                                              -- 131
  (SP ⟶ .prop, w!"\\operatorname{Irreducible}", w!"IsIrreducible", [cls 13]),                                    -- 132
  (SP ⟶ .prop, w!"\\operatorname{TotallyDisconnected}", w!"IsTotallyDisconnected", [cls 13]),                    -- 133
  (P ⟶ SP, w!"\\operatorname{cc}", w!"connectedComponent", [cls 13]),                                           -- 134
  -- (of the elements of a ring with a star)
  (P ⟶ .prop, w!"\\operatorname{SelfAdjoint}", w!"Leanify.Types.IsSelfAdjointOf", [cls 10, cls 93]),                             -- 135
  (P ⟶ .prop, w!"\\operatorname{StarNormal}", w!"Leanify.Types.IsStarNormalOf", [cls 10, cls 93]),                               -- 136
  -- (more maps between topological spaces)
  (PQ ⟶ .prop, w!"\\operatorname{OpenEmbedding}", w!"Topology.IsOpenEmbedding", [cls 13, cls 13 Q]),            -- 137
  (PQ ⟶ .prop, w!"\\operatorname{ClosedEmbedding}", w!"Topology.IsClosedEmbedding", [cls 13, cls 13 Q]),        -- 138
  (PQ ⟶ .prop, w!"\\operatorname{QuotientMap}", w!"Topology.IsQuotientMap", [cls 13, cls 13 Q]),                -- 139
  (PQ ⟶ .prop, w!"\\operatorname{ProperMap}", w!"IsProperMap", [cls 13, cls 13 Q]),                             -- 140
  (PQ ⟶ .prop, w!"\\operatorname{LocalHomeomorph}", w!"IsLocalHomeomorph", [cls 13, cls 13 Q]),                 -- 141
  -- (the greatest common divisor and the least common multiple in a GCD monoid)
  (P ⟶ P ⟶ P, w!"\\gcd", w!"Leanify.Types.gcdOf", [cls 152, cls 153]),                                                -- 142
  (P ⟶ P ⟶ P, w!"\\operatorname{lcm}", w!"Leanify.Types.lcmOf", [cls 152, cls 153]),                                 -- 143
  -- (batch 2: maximal and minimal elements)
  (P ⟶ .prop, w!"\\operatorname{IsMax}", w!"IsMax", [cls 30]),                                                     -- 144
  (P ⟶ .prop, w!"\\operatorname{IsMin}", w!"IsMin", [cls 30]),                                                     -- 145
  -- (batch 4: upper and lower sets, directed sets, inducing and measurable embeddings, the support)
  (SP ⟶ .prop, w!"\\operatorname{UpperSet}", w!"IsUpperSet", [cls 30]),                                           -- 146
  (SP ⟶ .prop, w!"\\operatorname{LowerSet}", w!"IsLowerSet", [cls 30]),                                           -- 147
  (SP ⟶ .prop, w!"\\operatorname{Directed}", w!"Leanify.Types.IsDirectedSetOf", [cls 30]),                         -- 148
  (PQ ⟶ .prop, w!"\\operatorname{Inducing}", w!"Topology.IsInducing", [cls 13, cls 13 Q]),                        -- 149
  (PQ ⟶ .prop, w!"\\operatorname{MeasurableEmbedding}", w!"MeasurableEmbedding", [cls 85, cls 85 Q]),             -- 150
  ((P ⟶ .real) ⟶ SP, w!"\\operatorname{supp}", w!"Leanify.Types.supportOf", []),                                         -- 151
  -- (maps on a set: injective on it, into, onto)
  (PQ ⟶ SP ⟶ .prop, w!"\\operatorname{InjOn}", w!"Set.InjOn", []),                                               -- 152
  (PQ ⟶ SP ⟶ SQ ⟶ .prop, w!"\\operatorname{SurjOn}", w!"Set.SurjOn", []),                                         -- 153
  (PQ ⟶ SP ⟶ SQ ⟶ .prop, w!"\\operatorname{BijOn}", w!"Set.BijOn", []),                                         -- 154
  (PQ ⟶ .prop, w!"\\operatorname{StronglyMeasurable}", w!"Leanify.Types.IsStronglyMeasurableMap", [cls 85, cls 13 Q]),  -- 155
  (P ⟶ P, w!"\\operatorname{succ}", w!"Order.succ", [cls 32, cls 165]),                                           -- 156
  (P ⟶ P, w!"\\operatorname{pred}", w!"Order.pred", [cls 32, cls 166]),                                       -- 157
  (SP ⟶ .prop, w!"\\operatorname{AddThreeAPFree}", w!"Leanify.Types.IsAddThreeAPFree", [cls 24]),      -- 158
  (SP ⟶ SP, w!"\\sqrt{#}", w!"Leanify.Types.radicalOf", [cls 11]),                                         -- 159
  (SP ⟶ SP, w!"\\operatorname{Jac}(#)", w!"Leanify.Types.jacobsonOf", [cls 11]),                          -- 160
  (SP ⟶ SP ⟶ SP, w!"#1 + #2", w!"Leanify.Types.idealSumOf", [cls 11]),                                      -- 161
  (SP ⟶ SP ⟶ SP, w!"#1 \\cdot #2", w!"Leanify.Types.idealProdOf", [cls 11]),                                -- 162
  (SP ⟶ SP, w!"#^{\\perp}", w!"Leanify.Types.orthComplementOf", [cls 26, clsR 28]),                     -- 163
  (P ⟶ P ⟶ SP, w!"[#1, #2]", w!"Set.Icc", [cls 32]),                                                     -- 164
  (P ⟶ P ⟶ SP, w!"(#1, #2)", w!"Set.Ioo", [cls 32]),                                                    -- 165
  (P ⟶ P ⟶ .prop, w!"\\sim", w!"Associated", [cls 3]),                                                  -- 166
  (SP ⟶ .prop, w!"\\operatorname{Subsingleton}", w!"Set.Subsingleton", []),                                -- 167
  (SP ⟶ SP ⟶ SP, w!"#1 \\triangle #2", w!"Leanify.Types.symmDiffOf", []),                                  -- 168
  (SP ⟶ SP ⟶ .prop, w!"\\operatorname{IsCompl}", w!"Leanify.Types.IsComplOf", []),                                      -- 169
  (SP ⟶ .prop, w!"\\operatorname{Convex}", w!"Leanify.Types.IsConvexSet", [cls 26, clsR 27]),                  -- 170
  (SP ⟶ SP, w!"\\operatorname{ext}", w!"Leanify.Types.extremePointsOf", [cls 26, clsR 27]),                     -- 171
  (SP ⟶ SP, w!"\\operatorname{conv}", w!"Leanify.Types.convexHullOf", [cls 26, clsR 27]),                      -- 172
  (SP ⟶ SP, w!"\\partial", w!"frontier", [cls 13]),                                                       -- 173
  (SP ⟶ .real, w!"\\operatorname{diam}", w!"Leanify.Types.diamOf", [cls 15]),                                      -- 174
  (P ⟶ SP, w!"\\operatorname{C}", w!"Leanify.Types.centralizerOf", [cls 4]),                             -- 175
  (SP ⟶ SP, w!"#^{c}", w!"Leanify.Types.complOf", []),                                                    -- 176
  (SP ⟶ SP, w!"\\operatorname{N}", w!"Leanify.Types.normalizerOf", [cls 4]),                              -- 177
  (P ⟶ SP, w!"\\operatorname{cl}_{conj}", w!"Leanify.Types.conjClassOf", [cls 4]),                       -- 178
  (P ⟶ SP, w!"\\langle #\\rangle", w!"Leanify.Types.cyclicSubgroupOf", [cls 4]),                         -- 179
  (P ⟶ SP, w!"(#)", w!"Leanify.Types.principalIdealOf", [cls 11]),                                     -- 180
  (SP ⟶ .prop, w!"\\operatorname{Bounded}", w!"Leanify.Types.IsBoundedSet", [cls 15]),                    -- 181
  (P ⟶ .real ⟶ SP, w!"B(#1,#2)", w!"Leanify.Types.openBallOf", [cls 15]),                                -- 182
  (P ⟶ .real ⟶ SP, w!"\\overline{B}(#1,#2)", w!"Leanify.Types.closedBallOf", [cls 15]),                  -- 183
  (SP ⟶ .prop, w!"\\operatorname{TotallyBounded}", w!"Leanify.Types.IsTotallyBoundedSet", [cls 15]),   -- 184
  (SP ⟶ .prop, w!"\\operatorname{Complete}", w!"Leanify.Types.IsCompleteSet", [cls 15]),               -- 185
  (SP ⟶ SP, w!"\\operatorname{Inv}", w!"Leanify.Types.invSetOf", [cls 4]),                              -- 186
  (Q ⟶ P ⟶ P, w!"\\cdot", w!"Leanify.Types.actOf", [cls 4 Q, clsOver 178 Q]),                          -- 187
  (P ⟶ SP, w!"\\operatorname{Orb}", w!"Leanify.Types.orbitOf", [cls 4 Q, clsOver 178 Q]),             -- 188
  (P ⟶ SQ, w!"\\operatorname{Stab}", w!"Leanify.Types.stabilizerOf", [cls 4 Q, clsOver 178 Q]),       -- 189
  (Q ⟶ P ⟶ P, w!"\\operatorname{vadd}", w!"Leanify.Types.vaddOf", [cls 168 Q, clsOver 179 Q]),                   -- 190
  (P ⟶ P ⟶ Q, w!"\\operatorname{vsub}", w!"Leanify.Types.vsubOf", [cls 168 Q, clsOver 179 Q])]

/-- The constants from 192 on (one list literal of all of them is too deep for the code
generator). -/
def table2 : List (Ty × Codes × Codes × List Ty) := [
  -- (batch 23: polynomials over a ring that the article binds, `cls 180` at the ring)
  (POL ⟶ .prop, w!"\\operatorname{Monic}", w!"Leanify.Types.IsMonicPoly", [cls 10]),                       -- 192
  (POL ⟶ P, w!"\\operatorname{lc}", w!"Leanify.Types.leadCoeffOf", [cls 10]),                            -- 193
  (POL ⟶ .real, w!"\\deg", w!"Leanify.Types.natDegreeOf", [cls 10]),                                   -- 194
  (POL ⟶ P ⟶ P, w!"\\operatorname{ev}", w!"Leanify.Types.evalPoly", [cls 11]),                           -- 195
  (POL ⟶ POL ⟶ POL, w!"\\circ", w!"Leanify.Types.compPoly", [cls 10]),                                  -- 196
  (POL ⟶ .prop, w!"\\operatorname{Separable}", w!"Leanify.Types.IsSeparablePoly", [cls 11]),            -- 197
  (POL ⟶ .prop, w!"\\operatorname{Squarefree}", w!"Leanify.Types.IsSquarefreePoly", [cls 11]),          -- 198
  (POL ⟶ .prop, w!"\\operatorname{Irreducible}", w!"Leanify.Types.IsIrreduciblePoly", [cls 10]),        -- 199
  (POL ⟶ .prop, w!"\\operatorname{Splits}", w!"Leanify.Types.SplitsPoly", [cls 12]),                    -- 200
  (POL ⟶ POL ⟶ POL, w!"+", w!"Leanify.Types.addPoly", [cls 10]),                                        -- 201
  (POL ⟶ POL ⟶ POL, w!"-", w!"Leanify.Types.subPoly", [cls 10]),                                        -- 202
  (POL ⟶ POL ⟶ POL, w!"\\cdot", w!"Leanify.Types.mulPoly", [cls 10]),                                  -- 203
  (POL ⟶ POL, w!"-", w!"Leanify.Types.negPoly", [cls 10]),                                              -- 204
  (POL ⟶ .real ⟶ POL, w!"^", w!"Leanify.Types.powPoly", [cls 10]),                                      -- 205
  (POL ⟶ .real, w!"\\operatorname{tdeg}", w!"Leanify.Types.natTrailingDegreeOf", [cls 10]),               -- 206
  (POL ⟶ POL, w!"\\operatorname{rev}", w!"Leanify.Types.reversePoly", [cls 10]),                         -- 207
  (POL ⟶ POL, w!"\\operatorname{mirror}", w!"Leanify.Types.mirrorPoly", [cls 10]),                       -- 208
  (POL ⟶ POL ⟶ POL, w!"\\bmod", w!"Leanify.Types.modByMonicOf", [cls 10]),                               -- 209
  (POL ⟶ POL ⟶ POL, w!"\\operatorname{div}", w!"Leanify.Types.divByMonicOf", [cls 10]),                 -- 210
  (POL ⟶ .prop, w!"\\operatorname{Primitive}", w!"Leanify.Types.IsPrimitivePoly", [cls 11]),            -- 211
  (POL ⟶ P, w!"\\operatorname{nextCoeff}", w!"Leanify.Types.nextCoeffOf", [cls 10]),                     -- 212
  (POL ⟶ .real ⟶ .prop, w!"\\operatorname{MonicOfDeg}", w!"Leanify.Types.IsMonicOfDegreePoly", [cls 10]), -- 213
  (POL ⟶ .real, w!"\\deg_s", w!"Leanify.Types.natSepDegreeOf", [cls 12]),                                -- 214
  (.real ⟶ POL, w!"\\Phi", w!"Leanify.Types.cyclotomicOf", [cls 10]),                                     -- 215
  (.real ⟶ POL, w!"x^{\\overline{#}}", w!"Leanify.Types.ascPochhammerOf", [cls 10]),                      -- 216
  (.real ⟶ POL, w!"x^{\\underline{#}}", w!"Leanify.Types.descPochhammerOf", [cls 10]),                    -- 217
  (P ⟶ cls 180 Q, w!"\\mu", w!"Leanify.Types.minpolyOf", [cls 11 Q, cls 10, clsOver 37 Q]),           -- 218
  (POL ⟶ P ⟶ .prop, w!"\\operatorname{IsRoot}", w!"Leanify.Types.IsRootPoly", [cls 11]),                -- 219
  (POL ⟶ POL, w!"#'", w!"Leanify.Types.derivPoly", [cls 10]),                                               -- 220
  (.real ⟶ POL ⟶ P, w!"\\operatorname{coeff}", w!"Leanify.Types.coeffOf", [cls 10]),                    -- 221
  -- (batch 24: simple graphs on a type of the article, `cls 181` at the type of the vertices)
  (GR ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{Adj}", w!"Leanify.Types.AdjOf", []),                           -- 222
  (GR ⟶ SP ⟶ .prop, w!"\\operatorname{Clique}", w!"Leanify.Types.IsCliqueOf", []),                      -- 223
  (GR ⟶ SP ⟶ .prop, w!"\\operatorname{Indep}", w!"Leanify.Types.IsIndepSetOf", []),                     -- 224
  (GR ⟶ SP ⟶ .prop, w!"\\operatorname{Cover}", w!"Leanify.Types.IsVertexCoverOf", []),                  -- 225
  (GR ⟶ .prop, w!"\\operatorname{Preconnected}", w!"Leanify.Types.PreconnectedOf", []),                 -- 226
  (GR ⟶ .prop, w!"\\operatorname{Connected}", w!"Leanify.Types.ConnectedOf", []),                       -- 227
  (GR, w!"K", w!"Leanify.Types.completeGraphOf", []),                                                       -- 228
  (GR ⟶ P ⟶ P ⟶ SP, w!"\\operatorname{CN}", w!"Leanify.Types.commonNeighborsOf", []),                  -- 229
  (GR ⟶ P ⟶ SP, w!"N", w!"Leanify.Types.neighborSetOf", []),                                              -- 230
  (GR ⟶ GR ⟶ .prop, w!"\\sqsubseteq", w!"Leanify.Types.IsContainedIn", []),                      -- 231
  (GR ⟶ GR ⟶ .prop, w!"\\operatorname{Free}", w!"Leanify.Types.FreeOf", []),                     -- 232
  (GR ⟶ .prop, w!"\\operatorname{CMP}", w!"Leanify.Types.IsCompleteMultipartiteOf", []),                -- 233
  (GR ⟶ SP ⟶ SP ⟶ .prop, w!"\\operatorname{Bip}", w!"Leanify.Types.IsBipartiteWithOf", []),             -- 234
  (P ⟶ GR, w!"\\operatorname{Star}", w!"Leanify.Types.starGraphOf", []),                                  -- 235
  (GR ⟶ P ⟶ .prop, w!"\\operatorname{Isolated}", w!"Leanify.Types.IsIsolatedOf", []),                   -- 236
  (GR ⟶ P ⟶ .prop, w!"\\operatorname{Universal}", w!"Leanify.Types.IsUniversalOf", []),                  -- 237
  -- (batch 25: square matrices over a ring of the article, indexed by another type of it)
  (MAT ⟶ P, w!"\\det", w!"Leanify.Types.detOf", [cls 11, cls 182 Q, cls 183 Q]),                         -- 238
  (MAT ⟶ P, w!"\\operatorname{tr}", w!"Leanify.Types.traceOf", [cls 10, cls 182 Q]),                      -- 239
  (MAT ⟶ MAT, w!"#^{\\top}", w!"Leanify.Types.transposeOf", []),                                         -- 240
  (MAT ⟶ MAT ⟶ MAT, w!"\\cdot", w!"Leanify.Types.mulMat", [cls 10, cls 182 Q]),                          -- 241
  (MAT ⟶ MAT ⟶ MAT, w!"+", w!"Leanify.Types.addMat", [cls 10]),                                           -- 242
  (MAT ⟶ Q ⟶ Q ⟶ P, w!"{#1}_{#2#3}", w!"Leanify.Types.entryOf", []),                                            -- 243
  (MAT ⟶ .prop, w!"\\operatorname{Symm}", w!"Leanify.Types.IsSymmMat", []),                             -- 244
  (MAT ⟶ Q ⟶ P, w!"\\operatorname{diag}", w!"Leanify.Types.diagOf", []),                                 -- 245
  (MAT ⟶ MAT ⟶ MAT, w!"\\odot", w!"Leanify.Types.hadamardOf", [cls 10]),                                 -- 246
  (MAT ⟶ MAT, w!"#^{*}", w!"Leanify.Types.conjTransposeOf", [cls 10, cls 93]),                             -- 247
  (MAT ⟶ .prop, w!"\\operatorname{Herm}", w!"Leanify.Types.IsHermitianMat", [cls 10, cls 93]),           -- 248
  (MAT ⟶ .prop, w!"\\operatorname{Diag}", w!"Leanify.Types.IsDiagMat", [cls 10]),                        -- 249
  (MAT, w!"1", w!"Leanify.Types.oneMat", [cls 10, cls 183 Q]),                                              -- 250
  (MAT ⟶ .prop, w!"\\operatorname{Nondeg}", w!"Leanify.Types.NondegenerateMat", [cls 11, cls 182 Q]),    -- 251
  (MAT ⟶ .prop, w!"\\operatorname{IsUnit}", w!"Leanify.Types.IsUnitMat", [cls 11, cls 182 Q, cls 183 Q]), -- 252
  (MAT ⟶ MAT ⟶ MAT, w!"-", w!"Leanify.Types.subMat", [cls 10]),                                           -- 253
  (MAT ⟶ MAT, w!"-", w!"Leanify.Types.negMat", [cls 10]),                                                  -- 254
  (MAT ⟶ .real ⟶ MAT, w!"^", w!"Leanify.Types.powMat", [cls 10, cls 182 Q, cls 183 Q]),                  -- 255
  (P ⟶ Q ⟶ Q ⟶ MAT, w!"E_{#2#3}(#1)", w!"Leanify.Types.singleOf", [cls 10, cls 183 Q]),                  -- 256
  (MAT ⟶ MAT, w!"\\operatorname{adj}", w!"Leanify.Types.adjugateOf", [cls 11, cls 182 Q, cls 183 Q]),     -- 257
  (MAT ⟶ POL, w!"\\chi", w!"Leanify.Types.charpolyOf", [cls 11, cls 182 Q, cls 183 Q]),                  -- 258
  -- (batch 27)
  (P, w!"\\bot", w!"Leanify.Types.botOf", [cls 30, cls 193]),                                              -- 259
  (P, w!"\\top", w!"Leanify.Types.topOf", [cls 30, cls 194]),                                              -- 260
  -- (batch 28: the half-open intervals and the rays of an ordered set)
  (P ⟶ P ⟶ SP, w!"(#1, #2]", w!"Set.Ioc", [cls 32]),                                                     -- 261
  (P ⟶ P ⟶ SP, w!"[#1, #2)", w!"Set.Ico", [cls 32]),                                                     -- 262
  (P ⟶ SP, w!"[#, \\infty)", w!"Set.Ici", [cls 32]),                                                    -- 263
  (P ⟶ SP, w!"(#, \\infty)", w!"Set.Ioi", [cls 32]),                                                    -- 264
  (P ⟶ SP, w!"(-\\infty, #]", w!"Set.Iic", [cls 32]),                                                   -- 265
  (P ⟶ SP, w!"(-\\infty, #)", w!"Set.Iio", [cls 32]),                                                   -- 266
  (cls 181 Q ⟶ MAT, w!"A", w!"Leanify.Types.adjMatrixOf", [cls 10, cls 182 Q, cls 183 Q]),                 -- 267
  -- (batch 29: the floor, the ceiling and the fractional part in a floor ring)
  (P ⟶ .real, w!"\\lfloor #\\rfloor", w!"Leanify.Types.floorOf", [cls 10, cls 34, cls 225]),               -- 268
  (P ⟶ .real, w!"\\lceil #\\rceil", w!"Leanify.Types.ceilOf", [cls 10, cls 34, cls 225]),                  -- 269
  (P ⟶ P, w!"\\operatorname{fract}", w!"Leanify.Types.fractOf", [cls 10, cls 34, cls 225]),                 -- 270
  -- (batch 30: relations of elements of an ordered set and of a space, and of maps)
  (P ⟶ P ⟶ .prop, w!"#1\\lessdot #2", w!"Leanify.Types.CovByOf", [cls 31]),                                 -- 271
  (P ⟶ P ⟶ .prop, w!"\\operatorname{WCovBy}", w!"Leanify.Types.WCovByOf", [cls 32]),                        -- 272
  (P ⟶ .prop, w!"\\operatorname{Atom}", w!"Leanify.Types.IsAtomOf", [cls 33, cls 193]),                     -- 273
  (P ⟶ .prop, w!"\\operatorname{Coatom}", w!"Leanify.Types.IsCoatomOf", [cls 33, cls 194]),                 -- 274
  (P ⟶ .prop, w!"\\operatorname{SuccLimit}", w!"Leanify.Types.IsSuccLimitOf", [cls 32]),                    -- 275
  (P ⟶ .prop, w!"\\operatorname{SuccPrelimit}", w!"Leanify.Types.IsSuccPrelimitOf", [cls 32]),              -- 276
  (P ⟶ .prop, w!"\\operatorname{PredLimit}", w!"Leanify.Types.IsPredLimitOf", [cls 32]),                    -- 277
  (P ⟶ .prop, w!"\\operatorname{PredPrelimit}", w!"Leanify.Types.IsPredPrelimitOf", [cls 32]),              -- 278
  (P ⟶ .prop, w!"\\operatorname{Regular}", w!"Leanify.Types.IsRegularElem", [cls 0]),                       -- 279
  (P ⟶ P ⟶ .prop, w!"\\operatorname{RelPrime}", w!"Leanify.Types.IsRelPrimeOf", [cls 3]),                   -- 280
  (P ⟶ P ⟶ .prop, w!"\\operatorname{Codisjoint}", w!"Leanify.Types.CodisjointOf", [cls 33, cls 194]),       -- 281
  (P ⟶ P ⟶ .prop, w!"#1\\rightsquigarrow #2", w!"Leanify.Types.SpecializesOf", [cls 13]),                   -- 282
  (P ⟶ P ⟶ .prop, w!"\\operatorname{Inseparable}", w!"Leanify.Types.InseparableOf", [cls 13]),              -- 283
  (SP ⟶ .prop, w!"\\operatorname{Antichain}", w!"Leanify.Types.IsAntichainLE", [cls 30]),                   -- 284
  (PQ ⟶ .prop, w!"\\operatorname{DenseRange}", w!"Leanify.Types.HasDenseRange", [cls 13 Q]),                -- 285
  (PQ ⟶ .prop, w!"\\operatorname{UniformInducing}", w!"Leanify.Types.IsUniformInducingOf", [cls 144, cls 144 Q]), -- 286
  (PQ ⟶ .prop, w!"\\operatorname{UniformEmbedding}", w!"Leanify.Types.IsUniformEmbeddingOf", [cls 144, cls 144 Q]), -- 287
  (.real ⟶ SP ⟶ SP, w!"\\operatorname{thickening}", w!"Leanify.Types.thickeningOf", [cls 196]),             -- 288
  (.real ⟶ SP ⟶ SP, w!"\\operatorname{cthickening}", w!"Leanify.Types.cthickeningOf", [cls 196])]           -- 289

/-- The constants, in the order of their indices: `(type, TeX name, Lean name, the classes
it needs)`. Each is written for every type `par 0` with those classes. -/
def table : List (Ty × Codes × Codes × List Ty) := table1 ++ table2                   -- 191

/-- The `i`-th constant at the type of the entry. -/
def k (i : Nat) : B := lift (.constAt i [P])
def k1 (i : Nat) (a : B) : B := app (k i) a
def k2 (i : Nat) (a b : B) : B := app2 (k i) a b

/-- The `i`-th constant at the two types of an entry about maps. -/
def kk (i : Nat) : B := lift (.constAt i [P, Q])
def kk1 (i : Nat) (a : B) : B := app (kk i) a
def kk2 (i : Nat) (a b : B) : B := app2 (kk i) a b

/-- A property of a map from the one type to the other. -/
def mapP (body : B → B) : Tm := close <| lamT PQ (fun _ => tt) body
/-- An adjective of such maps (`an injective map`, `$f$ is injective`). -/
def mapAdj (p : Phrase) (body : B → B) (doc : String) : Modifier :=
  { phrase := p, prenominal := true, ty := PQ, pred := mapP body, doc }
/-- A noun of such maps (`a homomorphism $\varphi\colon G\to H$`). -/
def mapNoun (sing plural : Phrase) (body : B → B) (doc : String) : Noun :=
  { sing, plural, ty := PQ, pred := mapP body, doc }

/-- A noun of types: the type has the classes `cs`. -/
def kind (sing plural : Phrase) (cs : List Nat) (doc : String) : Noun :=
  { sing, plural, ty := .kind 0, doc,
    pred := .lam (.kind 0) .tt (cs.foldr (fun c acc => Tm.mkAnd (.inst (cls c)) acc) .tt) }
/-- A noun of types whose classes are given as they stand (`NormedSpace ℝ α`). -/
def kindOf (sing plural : Phrase) (cs : List Ty) (doc : String) : Noun :=
  { sing, plural, ty := .kind 0, doc,
    pred := .lam (.kind 0) .tt (cs.foldr (fun c acc => Tm.mkAnd (.inst c) acc) .tt) }
/-- A noun of types over another type of the article, named after `over` or before the noun
(`a vector space $V$ over $K$`, `an $R$-module $M$`): the other type is `par 1` in the
classes. -/
def kindOver (sing plural : Phrase) (cs : List Ty) (doc : String) : Noun :=
  { kindOf sing plural cs doc with arg := some ([w!"over"], .kind 1, .tt) }
/-- An adjective of such a noun: the type has the class `c` too. -/
def kindAdj (p : Phrase) (c : Nat) (doc : String) : Modifier :=
  { phrase := p, prenominal := true, ty := .kind 0, doc, pred := .lam (.kind 0) .tt (.inst (cls c)) }

/-- A relation of two types, said of one about the other (`isomorphic to $v$`): the constant
`c`, a statement about the types `par 0` and `par 1` (and, of modules, the ring `par 2` of
their scalars), which has the classes it needs in its table. -/
def kindRel (p : Phrase) (c : Nat) (doc : String) (scalars : Bool := false) : Modifier :=
  { phrase := p, prenominal := false, ty := .kind 0, doc,
    pred := .lam (.kind 1) .tt (.lam (.kind 0) .tt (.constAt c ([P, Q] ++ (if scalars then [.par 2] else [])))) }

/-- A property of a set of elements. -/
def setP (body : B → B) : Tm := close <| lamT SP (fun _ => tt) body
/-- A property of a set and a structure that the article names (`P τ U`, the structure first,
as a modifier takes its variables). -/
def inP (body : B → B → B) : Tm := close <| lamT TOP (fun _ => tt) fun τ => lamT SP (fun _ => tt) fun u => body τ u
def preS (p : Phrase) (body : B → B) (doc : String) : Modifier :=
  { phrase := p, prenominal := true, ty := SP, pred := setP body, doc }
def preIn (p : Phrase) (body : B → B → B) (doc : String) : Modifier :=
  { phrase := p, prenominal := true, ty := SP, pred := inP body, doc }
def postIn (p : Phrase) (body : B → B → B) (doc : String) : Modifier :=
  { phrase := p, prenominal := false, ty := SP, pred := inP body, doc }
/-- A property of a topology that the article names. -/
def adjT (p : Phrase) (body : B → B) (doc : String) : Modifier :=
  { phrase := p, prenominal := true, ty := TOP, doc, pred := close <| lamT TOP (fun _ => tt) body }
/-- A comparison of the topology (the subject) with another (`P σ τ`, the other first). -/
def cmpT (p : Phrase) (body : B → B → B) (doc : String) : Modifier :=
  { phrase := p, prenominal := false, ty := TOP, doc,
    pred := close <| lamT TOP (fun _ => tt) fun σ => lamT TOP (fun _ => tt) fun τ => body τ σ }

/-- The elements of a set (`x ∈ A`), as the relation of a noun with its complement. -/
def elemOf : Tm := close <| lamT SP (fun _ => tt) fun a => lamT P (fun _ => tt) fun x => app a x
/-- The subsets of a set. -/
def subOf : Tm := close <| lamT SP (fun _ => tt) fun a => lamT SP (fun _ => tt) fun b =>
  allT P fun x => imp (app b x) (app a x)
/-- The whole type as the set a structure is on: every element is in it. -/
def onAll : Tm := close <| lamT SP (fun _ => tt) fun a => lamT TOP (fun _ => tt) fun _ => allT P fun x => app a x

/-- A noun of the elements that stand in a relation to a set (`an upper bound of $A$`):
`rel a x`. -/
def boundNoun (sing plural : Phrase) (rel : B → B → B) (doc : String) : Noun :=
  { sing, plural, ty := P, pred := close (lamT P (fun _ => tt) fun _ => tt), needsArg := true, doc,
    arg := some ([w!"of", w!"for"], SP, close <| lamT SP (fun _ => tt) fun a => lamT P (fun _ => tt) fun x => rel a x) }

/-- A relation on a set (`a relation $R$ on $A$`): between elements of the set. -/
def relOn : Tm := close <| lamT SP (fun _ => tt) fun a => lamT RP (fun _ => tt) fun r =>
  allT P fun x => allT P fun y => imp (app2 r x y) (and (app a x) (app a y))
/-- A noun of the relations between the elements of a type, with the set after `on`. -/
def relationNoun (sing plural : Phrase) (body : B → B) (doc : String) : Noun :=
  { sing, plural, ty := RP, pred := close <| lamT RP (fun _ => tt) body, arg := some ([w!"on"], SP, relOn), doc }
/-- An adjective of such relations. -/
def relationAdj (p : Phrase) (body : B → B) (doc : String) : Modifier :=
  { phrase := p, prenominal := true, ty := RP, pred := close <| lamT RP (fun _ => tt) body, doc }

/-- The binary operations on a type. -/
def OP : Ty := P ⟶ P ⟶ P
/-- A binary operation on a set (`a binary operation $\star$ on $A$`): the set is closed
under it. -/
def opOn : Tm := close <| lamT SP (fun _ => tt) fun a => lamT OP (fun _ => tt) fun o =>
  allT P fun x => allT P fun y => imp (app a x) (imp (app a y) (app a (app2 o x y)))
/-- A noun of the binary operations on a type, with the set after `on`. -/
def operationNoun (sing plural : Phrase) (doc : String) : Noun :=
  { sing, plural, ty := OP, pred := close <| lamT OP (fun _ => tt) fun _ => tt, arg := some ([w!"on"], SP, opOn), doc }
/-- An adjective of such operations. -/
def operationAdj (p : Phrase) (body : B → B) (doc : String) : Modifier :=
  { phrase := p, prenominal := true, ty := OP, pred := close <| lamT OP (fun _ => tt) body, doc }
/-- A noun of the elements that stand in a relation to an operation (`a neutral element for
$\star$`). -/
def operationElem (sing plural : Phrase) (rel : B → B → B) (doc : String) : Noun :=
  { sing, plural, ty := P, pred := close (lamT P (fun _ => tt) fun _ => tt), needsArg := true, doc,
    arg := some ([w!"of", w!"for"], OP, close <| lamT OP (fun _ => tt) fun o => lamT P (fun _ => tt) fun e => rel o e) }

def subsetNoun (sing plural : Phrase) (body : B → B) (doc : String) : Noun :=
  { sing, plural, ty := SP, pred := setP body, arg := some ([w!"of"], SP, subOf), doc }

/-- A noun of the elements with a property, with the set they are elements of after `of`
(`a unit of $R$`). -/
def elemNoun (sing plural : Phrase) (body : B → B) (doc : String) : Noun :=
  { sing, plural, ty := P, pred := close (lamT P (fun _ => tt) body), arg := some ([w!"of", w!"in"], SP, elemOf), doc }
/-- The whole type as a set, in the entries. -/
def all : B := lamT P (fun _ => tt) fun _ => tt
/-- A noun of subsets that means something else in each set it is said of (`a normal subgroup
of $H$` is normal in `H`): `rel a h` of its complement `a`. Said of a subject without the
complement (`$N$ is a normal subgroup`), it is said of the whole type. -/
def relNoun (sing plural : Phrase) (rel : B → B → B) (doc : String) : Noun :=
  { sing, plural, ty := SP, pred := close (lamT SP (fun _ => tt) fun _ => tt), needsArg := true, doc,
    arg := some ([w!"of", w!"in"], SP, close <| lamT SP (fun _ => tt) fun a => lamT SP (fun _ => tt) fun h => rel a h) }
/-- The same of elements (`a unit of $S$`). -/
def relElemNoun (sing plural : Phrase) (rel : B → B → B) (doc : String) : Noun :=
  { sing, plural, ty := P, pred := close (lamT P (fun _ => tt) fun _ => tt), needsArg := true, doc,
    arg := some ([w!"of", w!"in"], SP, close <| lamT SP (fun _ => tt) fun a => lamT P (fun _ => tt) fun x => rel a x) }
/-- An adjective of elements (`an idempotent element of $R$`, `$x$ is nilpotent`). -/
def elemAdj (p : Phrase) (body : B → B) (doc : String) : Modifier :=
  { phrase := p, prenominal := true, ty := P, pred := close (lamT P (fun _ => tt) body), doc }
/-- The whole type as a set. -/
def univ : Tm := .lam P .tt .tt
/-- A phrase after a noun of types with a number (`a group of order $v$`): what `stmt` says of
the number, `loc 1`, about the type. -/
def kindNum (p : Phrase) (stmt : Tm) (doc : String) : Modifier :=
  { phrase := p, prenominal := false, ty := .kind 0, doc, pred := .lam .real .tt (.lam (.kind 0) .tt stmt) }

/-- The number of elements of the whole type, in the entries. -/
def card : B := k1 85 all
/-- A phrase after a noun of types about the number of its elements (`a group of prime
order`): the type is finite and `p` holds of the number. -/
def kindOrder (ph : Phrase) (p : B → B) (doc : String) : Modifier :=
  { phrase := ph, prenominal := false, ty := .kind 0, doc,
    pred := .lam (.kind 0) .tt (close <| and (lt (num 0) card) (p card)) }
/-- `n` is even, `n` is odd, `n` is divisible by no square but `1`. -/
def evenB (n : B) : B := exR fun j => and (isInt j) (eq n (mul (num 2) j))
def oddB (n : B) : B := exR fun j => and (isInt j) (eq n (add (mul (num 2) j) (num 1)))
def squarefreeB (n : B) : B := allInt fun j => imp (divides (mul j j) n) (eq (mul j j) (num 1))

/-- A noun of the sequences of elements of a type, or of a set of them (`a sequence $(x_n)$
in $X$`): every term is in the set. -/
def seqNoun (sing plural : Phrase) (preps : List Codes) (doc : String) : Noun :=
  { sing, plural, ty := SEQ, pred := close (lamT SEQ (fun _ => tt) fun _ => tt), seq := true, needsArg := true, doc,
    arg := some (preps, SP, close <| lamT SP (fun _ => tt) fun a => lamT SEQ (fun _ => tt) fun x =>
      allR fun n => imp (isNat n) (app a (app x n))) }
/-- An adjective of such sequences. -/
def seqAdj (p : Phrase) (prenominal : Bool) (body : B → B) (doc : String) : Modifier :=
  { phrase := p, prenominal, ty := SEQ, pred := close <| lamT SEQ (fun _ => tt) body, doc }
/-- A phrase of a sequence with the point it is said about (`convergent to $v$`). -/
def seqTo (p : Phrase) (doc : String) : Modifier :=
  { phrase := p, prenominal := false, ty := SEQ, doc,
    pred := close <| lamT P (fun _ => tt) fun l => lamT SEQ (fun _ => tt) fun x => k2 69 x l }

/-- `C^*` as it is written before `-algebra`, with and without braces around the star. -/
def cstar : List MTok := [.id [67], .sym 94, .sym 42]
def cstarBraced : List MTok := [.id [67], .sym 94, .lb, .sym 42, .rb]

/-! ## Segments: entries added in parallel

Several people (or agents) can add entries at the same time, each in a segment of its own, so
that no two of them write the same lines. A segment has the same lists as the vocabulary: its
classes follow the classes above, its constants the table above, and its nouns, modifiers,
notions and notations follow those of the vocabulary. The number of a class or a constant is
its place in the whole list, which depends on the segments before it, so inside a segment
a number of the segment is written from its first one: `K0 + i` is the `i`-th class of the
segment (from `0`) and `C0 + j` its `j`-th constant (`cls (K0 + 2)`, `k1 (C0 + 5)`,
`gives := [K0 + 1, 33]`). Numbers of the entries above are written as they are. A segment
does not use the numbers of another segment, and has no class that the vocabulary has already
(a second class with the same Lean name is not found where the first one is given).
`mathlib-gap/README.md` (Working in parallel) says how the work is shared out. -/

namespace SegA1
/-- The number of the first class of the segment, and of its first constant. -/
def K0 : Nat := 237
def C0 : Nat := 290
-- «SegA1: classes»
def classes : List TyCon := [
  { name := w!"generalized Heyting algebra", lean := w!"GeneralizedHeytingAlgebra", gives := [81, 194] },
  { name := w!"generalized co-Heyting algebra", lean := w!"GeneralizedCoheytingAlgebra", gives := [81, 193] },
  { name := w!"bi-Heyting algebra", lean := w!"BiheytingAlgebra", gives := [129, 221] },
  { name := w!"complete Boolean algebra", lean := w!"CompleteBooleanAlgebra", gives := [83, 84] },
  { name := w!"coframe", lean := w!"Order.Coframe", gives := [83, 221] },
  { name := w!"complete distributive lattice", lean := w!"CompleteDistribLattice", gives := [220, K0 + 4, K0 + 2] },
  { name := w!"completely distributive lattice", lean := w!"CompletelyDistribLattice", gives := [K0 + 5] },
  { name := w!"complete atomic Boolean algebra", lean := w!"CompleteAtomicBooleanAlgebra", gives := [K0 + 3, K0 + 6] },
  { name := w!"complete join-semilattice", lean := w!"CompleteSemilatticeSup", gives := [33] },
  { name := w!"complete meet-semilattice", lean := w!"CompleteSemilatticeInf", gives := [33] },
  { name := w!"conditionally complete linear order with a least element", lean := w!"ConditionallyCompleteLinearOrderBot", gives := [200, 193] },
  { name := w!"conditionally complete partial order with suprema", lean := w!"ConditionallyCompletePartialOrderSup", gives := [33] },
  { name := w!"conditionally complete partial order with infima", lean := w!"ConditionallyCompletePartialOrderInf", gives := [33] },
  { name := w!"conditionally complete partial order", lean := w!"ConditionallyCompletePartialOrder", gives := [K0 + 11, K0 + 12] },
  { name := w!"complete partial order", lean := w!"CompletePartialOrder", gives := [33, 193] },
  { name := w!"chain-complete partial order", lean := w!"ChainCompletePartialOrder", gives := [33] },
  { name := w!"complemented", lean := w!"ComplementedLattice", needs := [81, 195], prop := true },
  { name := w!"atomic", lean := w!"IsAtomic", needs := [33, 193], prop := true },
  { name := w!"coatomic", lean := w!"IsCoatomic", needs := [33, 194], prop := true },
  { name := w!"atomistic", lean := w!"IsAtomistic", needs := [33, 193], prop := true },
  { name := w!"coatomistic", lean := w!"IsCoatomistic", needs := [33, 194], prop := true },
  { name := w!"strongly atomic", lean := w!"IsStronglyAtomic", needs := [32], prop := true },
  { name := w!"strongly coatomic", lean := w!"IsStronglyCoatomic", needs := [32], prop := true },
  { name := w!"compactly generated", lean := w!"IsCompactlyGenerated", needs := [83], prop := true },
  { name := w!"upper modular", lean := w!"IsUpperModularLattice", needs := [81], prop := true },
  { name := w!"lower modular", lean := w!"IsLowerModularLattice", needs := [81], prop := true },
  { name := w!"weakly upper modular", lean := w!"IsWeakUpperModularLattice", needs := [81], prop := true },
  { name := w!"weakly lower modular", lean := w!"IsWeakLowerModularLattice", needs := [81], prop := true },
  { name := w!"simple order", lean := w!"IsSimpleOrder", needs := [30, 195], prop := true },
  { name := w!"well-quasi-ordered", lean := w!"WellQuasiOrderedLE", needs := [30], prop := true },
  { name := w!"locally finite order with finite initial segments", lean := w!"LocallyFiniteOrderBot", needs := [32] },
  { name := w!"locally finite order with finite final segments", lean := w!"LocallyFiniteOrderTop", needs := [32] },
  { name := w!"conversely well-founded", lean := w!"WellFoundedGT", needs := [31], prop := true },
  { name := w!"no greatest element", lean := w!"NoTopOrder", needs := [30], prop := true },
  { name := w!"no least element", lean := w!"NoBotOrder", needs := [30], prop := true },
  { name := w!"codirected", lean := w!"IsCodirectedOrder", needs := [30], prop := true },
  { name := w!"succ-archimedean", lean := w!"IsSuccArchimedean", needs := [32, 165], prop := true },
  { name := w!"pred-archimedean", lean := w!"IsPredArchimedean", needs := [32, 166], prop := true }]
-- «SegA1: constants» `(type, TeX name, Lean name, the classes it needs)`
def table : List (Ty × Codes × Codes × List Ty) := [
  (P ⟶ .prop, w!"\\operatorname{SupIrred}", w!"Leanify.Types.SupIrredOf", [cls 81]),
  (P ⟶ .prop, w!"\\operatorname{InfIrred}", w!"Leanify.Types.InfIrredOf", [cls 81]),
  (P ⟶ .prop, w!"\\operatorname{SupPrime}", w!"Leanify.Types.SupPrimeOf", [cls 81]),
  (P ⟶ .prop, w!"\\operatorname{InfPrime}", w!"Leanify.Types.InfPrimeOf", [cls 81]),
  (P ⟶ .prop, w!"\\operatorname{Complemented}", w!"Leanify.Types.IsComplementedOf", [cls 81, cls 195]),
  (SP ⟶ .prop, w!"\\operatorname{SupClosed}", w!"Leanify.Types.IsSupClosed", [cls 81]),
  (SP ⟶ .prop, w!"\\operatorname{InfClosed}", w!"Leanify.Types.IsInfClosed", [cls 81]),
  (SP ⟶ .prop, w!"\\operatorname{Sublattice}", w!"Leanify.Types.IsSublatticeOf", [cls 81]),
  (SP ⟶ .prop, w!"\\operatorname{OrderIdeal}", w!"Leanify.Types.IsOrderIdeal", [cls 30]),
  (SP ⟶ .prop, w!"\\operatorname{OrderFilter}", w!"Leanify.Types.IsOrderFilter", [cls 32]),
  (SP ⟶ .prop, w!"\\operatorname{Cofinal}", w!"Leanify.Types.IsCofinalOf", [cls 30]),
  (SP ⟶ .prop, w!"\\operatorname{Coinitial}", w!"Leanify.Types.IsCoinitialOf", [cls 30]),
  (SP ⟶ .prop, w!"\\operatorname{MaxChain}", w!"Leanify.Types.IsMaxChainLE", [cls 30]),
  (SP ⟶ .prop, w!"\\operatorname{MaxAntichain}", w!"Leanify.Types.IsMaxAntichainLE", [cls 30]),
  (P ⟶ .prop, w!"\\operatorname{IsBot}", w!"Leanify.Types.IsBotOf", [cls 30]),
  (P ⟶ .prop, w!"\\operatorname{IsTop}", w!"Leanify.Types.IsTopOf", [cls 30]),
  (P ⟶ P ⟶ SP, w!"\\operatorname{uIcc}", w!"Leanify.Types.uIccOf", [cls 81]),
  (P ⟶ P ⟶ SP, w!"\\operatorname{uIoo}", w!"Leanify.Types.uIooOf", [cls 34]),
  (SP ⟶ .prop, w!"\\operatorname{PWO}", w!"Leanify.Types.IsPWOOf", [cls 32]),
  (SP ⟶ .prop, w!"\\operatorname{WF}", w!"Leanify.Types.IsWFOf", [cls 31]),
  (PQ ⟶ .prop, w!"\\operatorname{ScottContinuous}", w!"Leanify.Types.IsScottContinuous", [cls 32, cls 32 Q]),
  (PQ ⟶ .prop, w!"\\operatorname{LeftOrdContinuous}", w!"Leanify.Types.IsLeftOrdContinuous", [cls 32, cls 32 Q]),
  (PQ ⟶ .prop, w!"\\operatorname{RightOrdContinuous}", w!"Leanify.Types.IsRightOrdContinuous", [cls 32, cls 32 Q]),
  (PQ ⟶ (Q ⟶ P) ⟶ .prop, w!"\\operatorname{GaloisConnection}", w!"Leanify.Types.IsGaloisConnection", [cls 32, cls 32 Q])]
-- «SegA1: nouns of types»
def kinds : List Noun := [
  kind phrase!"generalized heyting algebra" phrase!"generalized heyting algebras" [K0 + 0] "a lattice with a greatest element and an implication `a ⇨ b`, right adjoint to the meet (Mathlib `GeneralizedHeytingAlgebra`)",
  kind phrase!"generalized co-heyting algebra" phrase!"generalized co-heyting algebras" [K0 + 1] "a lattice with a least element and a difference `a \\ b`, left adjoint to the join (Mathlib `GeneralizedCoheytingAlgebra`)",
  kind phrase!"bi-heyting algebra" phrase!"bi-heyting algebras" [K0 + 2] "a Heyting algebra that is a co-Heyting algebra (Mathlib `BiheytingAlgebra`)",
  kind phrase!"complete boolean algebra" phrase!"complete boolean algebras" [K0 + 3] "a Boolean algebra that is a complete lattice (Mathlib `CompleteBooleanAlgebra`)",
  kind phrase!"coframe" phrase!"coframes" [K0 + 4] "a complete lattice in which binary joins distribute over arbitrary meets (Mathlib `Order.Coframe`)",
  kind phrase!"complete distributive lattice" phrase!"complete distributive lattices" [K0 + 5] "a frame that is a coframe (Mathlib `CompleteDistribLattice`)",
  kind phrase!"completely distributive lattice" phrase!"completely distributive lattices" [K0 + 6] "a complete lattice in which arbitrary meets distribute over arbitrary joins (Mathlib `CompletelyDistribLattice`)",
  kind phrase!"complete atomic boolean algebra" phrase!"complete atomic boolean algebras" [K0 + 7] "a complete Boolean algebra that is completely distributive (Mathlib `CompleteAtomicBooleanAlgebra`)",
  kind phrase!"complete join-semilattice" phrase!"complete join-semilattices" [K0 + 8] "a partial order in which every set has a supremum (Mathlib `CompleteSemilatticeSup`)",
  kind phrase!"complete meet-semilattice" phrase!"complete meet-semilattices" [K0 + 9] "a partial order in which every set has an infimum (Mathlib `CompleteSemilatticeInf`)",
  kind phrase!"conditionally complete linear order with a least element" phrase!"conditionally complete linear orders with a least element" [K0 + 10] "(Mathlib `ConditionallyCompleteLinearOrderBot`)",
  kind phrase!"conditionally complete partial order with suprema" phrase!"conditionally complete partial orders with suprema" [K0 + 11] "a partial order in which every nonempty set that is bounded above has a supremum (Mathlib `ConditionallyCompletePartialOrderSup`)",
  kind phrase!"conditionally complete partial order with infima" phrase!"conditionally complete partial orders with infima" [K0 + 12] "a partial order in which every nonempty set that is bounded below has an infimum (Mathlib `ConditionallyCompletePartialOrderInf`)",
  kind phrase!"conditionally complete partial order" phrase!"conditionally complete partial orders" [K0 + 13] "(Mathlib `ConditionallyCompletePartialOrder`)",
  kind phrase!"complete partial order" phrase!"complete partial orders" [K0 + 14] "a partial order with a least element in which every directed set has a supremum (Mathlib `CompletePartialOrder`)",
  kind phrase!"directed-complete partial order" phrase!"directed-complete partial orders" [K0 + 14] "(Mathlib `CompletePartialOrder`)",
  kind phrase!"chain-complete partial order" phrase!"chain-complete partial orders" [K0 + 15] "a partial order in which every nonempty chain has a supremum (Mathlib `ChainCompletePartialOrder`)",
  kind phrase!"codirected set" phrase!"codirected sets" [30, K0 + 35] "an ordered set in which every two elements have a common lower bound (Mathlib `LE`, `IsCodirectedOrder`)",
  kind phrase!"simple order" phrase!"simple orders" [33, 195, K0 + 28] "a partial order with exactly two elements, the least and the greatest (Mathlib `PartialOrder`, `BoundedOrder`, `IsSimpleOrder`)"]
-- «SegA1: modifiers of nouns of types»
def kindMods : List Modifier := [
  { phrase := phrase!"complemented", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 16))),
    doc := "of a lattice with a least and a greatest element: every element has a complement (Mathlib `ComplementedLattice`)" },
  { phrase := phrase!"complemented", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (Tm.mkAnd (.inst (cls 195)) (.inst (cls (K0 + 16)))),
    doc := "before a noun: with the bound that the class needs, of a lattice with a least and a greatest element: every element has a complement (Mathlib `ComplementedLattice`)" },
  { phrase := phrase!"atomic", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 17))),
    doc := "of an ordered set with a least element: every element but the least has an atom below it (Mathlib `IsAtomic`)" },
  { phrase := phrase!"atomic", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (Tm.mkAnd (.inst (cls 193)) (.inst (cls (K0 + 17)))),
    doc := "before a noun: with the bound that the class needs, of an ordered set with a least element: every element but the least has an atom below it (Mathlib `IsAtomic`)" },
  { phrase := phrase!"coatomic", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 18))),
    doc := "of an ordered set with a greatest element: every element but the greatest has a coatom above it (Mathlib `IsCoatomic`)" },
  { phrase := phrase!"coatomic", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (Tm.mkAnd (.inst (cls 194)) (.inst (cls (K0 + 18)))),
    doc := "before a noun: with the bound that the class needs, of an ordered set with a greatest element: every element but the greatest has a coatom above it (Mathlib `IsCoatomic`)" },
  { phrase := phrase!"atomistic", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 19))),
    doc := "of an ordered set with a least element: every element is the supremum of a set of atoms (Mathlib `IsAtomistic`)" },
  { phrase := phrase!"atomistic", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (Tm.mkAnd (.inst (cls 193)) (.inst (cls (K0 + 19)))),
    doc := "before a noun: with the bound that the class needs, of an ordered set with a least element: every element is the supremum of a set of atoms (Mathlib `IsAtomistic`)" },
  { phrase := phrase!"coatomistic", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 20))),
    doc := "of an ordered set with a greatest element: every element is the infimum of a set of coatoms (Mathlib `IsCoatomistic`)" },
  { phrase := phrase!"coatomistic", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (Tm.mkAnd (.inst (cls 194)) (.inst (cls (K0 + 20)))),
    doc := "before a noun: with the bound that the class needs, of an ordered set with a greatest element: every element is the infimum of a set of coatoms (Mathlib `IsCoatomistic`)" },
  kindAdj phrase!"strongly atomic" (K0 + 21) "of an ordered set: where `a < b`, some element covers `a` and is at most `b` (Mathlib `IsStronglyAtomic`)",
  kindAdj phrase!"strongly coatomic" (K0 + 22) "of an ordered set: where `a < b`, some element is covered by `b` and is at least `a` (Mathlib `IsStronglyCoatomic`)",
  kindAdj phrase!"compactly generated" (K0 + 23) "of a complete lattice: every element is the supremum of compact elements (Mathlib `IsCompactlyGenerated`)",
  kindAdj phrase!"upper modular" (K0 + 24) "of a lattice: `a ⊔ b` covers `a` and `b` where one of them covers `a ⊓ b` (Mathlib `IsUpperModularLattice`)",
  kindAdj phrase!"lower modular" (K0 + 25) "of a lattice: `a` and `b` cover `a ⊓ b` where `a ⊔ b` covers one of them (Mathlib `IsLowerModularLattice`)",
  kindAdj phrase!"weakly upper modular" (K0 + 26) "of a lattice: `a ⊔ b` covers `a` and `b` where both cover `a ⊓ b` (Mathlib `IsWeakUpperModularLattice`)",
  kindAdj phrase!"weakly lower modular" (K0 + 27) "of a lattice: `a` and `b` cover `a ⊓ b` where `a ⊔ b` covers both (Mathlib `IsWeakLowerModularLattice`)",
  kindAdj phrase!"well-quasi-ordered" (K0 + 29) "of an ordered set: every sequence has terms `a_m ≤ a_n` with `m < n` (Mathlib `WellQuasiOrderedLE`)",
  kindAdj phrase!"conversely well-founded" (K0 + 32) "of an ordered set: every nonempty subset has a maximal element (Mathlib `WellFoundedGT`)",
  kindAdj phrase!"dually well-founded" (K0 + 32) "(Mathlib `WellFoundedGT`)",
  kindAdj phrase!"codirected" (K0 + 35) "of an ordered set: every two elements have a common lower bound (Mathlib `IsCodirectedOrder`)",
  kindAdj phrase!"succ-archimedean" (K0 + 36) "of an ordered set with successors: from `a ≤ b`, finitely many successors of `a` reach `b` (Mathlib `IsSuccArchimedean`)",
  kindAdj phrase!"pred-archimedean" (K0 + 37) "of an ordered set with predecessors: from `a ≤ b`, finitely many predecessors of `b` reach `a` (Mathlib `IsPredArchimedean`)",
  { phrase := phrase!"with finite initial segments", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 30))),
    doc := "of an ordered set: every set `(-∞, a]` is finite (Mathlib `LocallyFiniteOrderBot`)" },
  { phrase := phrase!"with finite final segments", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 31))),
    doc := "of an ordered set: every set `[a, ∞)` is finite (Mathlib `LocallyFiniteOrderTop`)" },
  { phrase := phrase!"without a greatest element", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 33))),
    doc := "of an ordered set: no element is above all others (Mathlib `NoTopOrder`)" },
  { phrase := phrase!"without a least element", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 34))),
    doc := "of an ordered set: no element is below all others (Mathlib `NoBotOrder`)" }]
-- «SegA1: nouns»
def nouns : List Noun := [
  subsetNoun phrase!"sublattice" phrase!"sublattices" (k1 (C0 + 7)) "of a lattice: a subset closed under joins and meets (Mathlib `IsSublattice`)",
  subsetNoun phrase!"order ideal" phrase!"order ideals" (k1 (C0 + 8)) "of an ordered set: a nonempty directed lower set (Mathlib `Order.IsIdeal`)",
  subsetNoun phrase!"order filter" phrase!"order filters" (k1 (C0 + 9)) "of an ordered set: a nonempty upper set in which every two elements have a lower bound in it (Mathlib `Order.IsPFilter`)",
  subsetNoun phrase!"maximal chain" phrase!"maximal chains" (k1 (C0 + 12)) "of an ordered set: a chain that no chain contains properly (Mathlib `IsMaxChain (· ≤ ·)`)",
  subsetNoun phrase!"maximal antichain" phrase!"maximal antichains" (k1 (C0 + 13)) "of an ordered set: an antichain that no antichain contains properly (Mathlib `IsMaxAntichain (· ≤ ·)`)",
  elemNoun phrase!"bottom element" phrase!"bottom elements" (k1 (C0 + 14)) "of an ordered set: an element below all others (Mathlib `IsBot`)",
  elemNoun phrase!"top element" phrase!"top elements" (k1 (C0 + 15)) "of an ordered set: an element above all others (Mathlib `IsTop`)",
  { sing := phrase!"lower adjoint", plural := phrase!"lower adjoints", ty := PQ, pred := mapP (fun _ => tt), needsArg := true,
    arg := some ([w!"of"], Q ⟶ P, close <| lamT (Q ⟶ P) (fun _ => tt) fun u => lamT PQ (fun _ => tt) fun l => kk2 (C0 + 23) l u),
    doc := "of a map between ordered sets, said of a map the other way: `l a ≤ b` exactly when `a ≤ u b` (Mathlib `GaloisConnection l u`)" }]
-- «SegA1: modifiers»
def mods : List Modifier := [
  elemAdj phrase!"sup-irreducible" (k1 (C0 + 0)) "of an element of a lattice: not minimal, and not the join of two other elements (Mathlib `SupIrred`)",
  elemAdj phrase!"join-irreducible" (k1 (C0 + 0)) "(Mathlib `SupIrred`)",
  elemAdj phrase!"inf-irreducible" (k1 (C0 + 1)) "of an element of a lattice: not maximal, and not the meet of two other elements (Mathlib `InfIrred`)",
  elemAdj phrase!"meet-irreducible" (k1 (C0 + 1)) "(Mathlib `InfIrred`)",
  elemAdj phrase!"sup-prime" (k1 (C0 + 2)) "of an element of a lattice: not minimal, and below `b ⊔ c` only where it is below `b` or `c` (Mathlib `SupPrime`)",
  elemAdj phrase!"join-prime" (k1 (C0 + 2)) "(Mathlib `SupPrime`)",
  elemAdj phrase!"inf-prime" (k1 (C0 + 3)) "of an element of a lattice: not maximal, and above `b ⊓ c` only where it is above `b` or `c` (Mathlib `InfPrime`)",
  elemAdj phrase!"meet-prime" (k1 (C0 + 3)) "(Mathlib `InfPrime`)",
  elemAdj phrase!"complemented" (k1 (C0 + 4)) "of an element of a bounded lattice: it has a complement (Mathlib `IsComplemented`)",
  preS phrase!"sup-closed" (k1 (C0 + 5)) "of a subset of a lattice: with two elements, their join (Mathlib `SupClosed`)",
  preS phrase!"inf-closed" (k1 (C0 + 6)) "of a subset of a lattice: with two elements, their meet (Mathlib `InfClosed`)",
  preS phrase!"cofinal" (k1 (C0 + 10)) "of a subset of an ordered set: every element is below one of it (Mathlib `IsCofinal`)",
  preS phrase!"coinitial" (k1 (C0 + 11)) "of a subset of an ordered set: every element is above one of it (Mathlib `IsCoinitial`)",
  preS phrase!"partially well-ordered" (k1 (C0 + 18)) "of a subset of an ordered set: every sequence in it has terms `a_m ≤ a_n` with `m < n` (Mathlib `Set.IsPWO`)",
  preS phrase!"well-founded" (k1 (C0 + 19)) "of a subset of an ordered set: every nonempty subset of it has a minimal element (Mathlib `Set.IsWF`)",
  mapAdj phrase!"scott continuous" (kk1 (C0 + 20)) "of a map between ordered sets: it preserves the suprema of directed sets (Mathlib `ScottContinuous`)",
  mapAdj phrase!"scott-continuous" (kk1 (C0 + 20)) "(Mathlib `ScottContinuous`)",
  mapAdj phrase!"left order continuous" (kk1 (C0 + 21)) "of a map between ordered sets: it preserves suprema (Mathlib `LeftOrdContinuous`)",
  mapAdj phrase!"right order continuous" (kk1 (C0 + 22)) "of a map between ordered sets: it preserves infima (Mathlib `RightOrdContinuous`)"]
-- «SegA1: notions»
def notions : List Notion := [
  { name := phrase!"closed interval between $v$ and $v$", ty := P ⟶ P ⟶ SP, value := .constAt (C0 + 16) [P],
    doc := "in a lattice: the elements between the meet and the join of the two, whichever is the larger (Mathlib `Set.uIcc`)" },
  { name := phrase!"open interval between $v$ and $v$", ty := P ⟶ P ⟶ SP, value := .constAt (C0 + 17) [P],
    doc := "in a totally ordered set: the elements strictly between the two, whichever is the larger (Mathlib `Set.uIoo`)" }]
-- «SegA1: notations»
def methods : List Method := []
end SegA1

-- (the numbers of the first segment follow the lists above)
#guard SegA1.K0 == classes.length
#guard SegA1.C0 == table.length

namespace SegB1
/-- The number of the first class of the segment, and of its first constant. -/
def K0 : Nat := 275
def C0 : Nat := 314
-- «SegB1: classes»
def classes : List TyCon := [
  -- (magmas, cancellation, ordered monoids, unique products: round 1)
  { name := w!"commutative magma", lean := w!"CommMagma", gives := [0], carried := [.mul] },                 -- K0 + 0
  { name := w!"additive commutative magma", lean := w!"AddCommMagma", gives := [6], carried := [.add] },     -- K0 + 1
  { name := w!"commutative division monoid", lean := w!"DivisionCommMonoid", gives := [217, 80], carried := [.mul] }, -- K0 + 2
  { name := w!"commutative subtraction monoid", lean := w!"SubtractionCommMonoid", gives := [218, 169], carried := [.add] }, -- K0 + 3
  { name := w!"left cancellative semigroup", lean := w!"LeftCancelSemigroup", gives := [79], carried := [.mul] }, -- K0 + 4
  { name := w!"right cancellative semigroup", lean := w!"RightCancelSemigroup", gives := [79], carried := [.mul] }, -- K0 + 5
  { name := w!"left cancellative additive semigroup", lean := w!"AddLeftCancelSemigroup", gives := [215], carried := [.add] }, -- K0 + 6
  { name := w!"right cancellative additive semigroup", lean := w!"AddRightCancelSemigroup", gives := [215], carried := [.add] }, -- K0 + 7
  { name := w!"left cancellative additive monoid", lean := w!"AddLeftCancelMonoid", gives := [167, K0 + 6], carried := [.add] }, -- K0 + 8
  { name := w!"cancellative additive commutative monoid", lean := w!"AddCancelCommMonoid", gives := [169, K0 + 8], carried := [.add] }, -- K0 + 9
  { name := w!"semigroup with zero", lean := w!"SemigroupWithZero", gives := [79, 212], carried := [.mul] }, -- K0 + 10
  { name := w!"cancellative", lean := w!"IsCancelMulZero", needs := [0, 7], prop := true },                  -- K0 + 11
  { name := w!"left cancellative", lean := w!"IsLeftCancelMulZero", needs := [0, 7], prop := true },         -- K0 + 12
  { name := w!"right cancellative", lean := w!"IsRightCancelMulZero", needs := [0, 7], prop := true },       -- K0 + 13
  { name := w!"commutative multiplication", lean := w!"IsMulCommutative", needs := [0], prop := true },      -- K0 + 14
  { name := w!"commutative addition", lean := w!"IsAddCommutative", needs := [6], prop := true },            -- K0 + 15
  { name := w!"torsion-free", lean := w!"IsAddTorsionFree", needs := [167], prop := true },                  -- K0 + 16
  { name := w!"cyclic", lean := w!"IsAddCyclic", needs := [168], prop := true },                             -- K0 + 17
  { name := w!"cancellative addition", lean := w!"IsCancelAdd", needs := [6], prop := true },                -- K0 + 18
  { name := w!"left cancellative addition", lean := w!"IsLeftCancelAdd", needs := [6], prop := true },       -- K0 + 19
  { name := w!"right cancellative addition", lean := w!"IsRightCancelAdd", needs := [6], prop := true },     -- K0 + 20
  { name := w!"canonically ordered", lean := w!"CanonicallyOrderedMul", needs := [0, 30], prop := true },    -- K0 + 21
  { name := w!"ordered cancellative commutative monoid", lean := w!"IsOrderedCancelMonoid", needs := [80, 32], prop := true }, -- K0 + 22
  { name := w!"linearly ordered additive commutative monoid with top", lean := w!"LinearOrderedAddCommMonoidWithTop", gives := [169, 34], carried := [.add] }, -- K0 + 23
  { name := w!"linearly ordered additive commutative group with top", lean := w!"LinearOrderedAddCommGroupWithTop", gives := [K0 + 23, 8, 9], carried := [.add] }, -- K0 + 24
  { name := w!"unique products", lean := w!"UniqueProds", needs := [0], prop := true },                      -- K0 + 25
  { name := w!"unique sums", lean := w!"UniqueSums", needs := [6], prop := true },                           -- K0 + 26
  { name := w!"two unique products", lean := w!"TwoUniqueProds", needs := [0], prop := true },               -- K0 + 27
  { name := w!"two unique sums", lean := w!"TwoUniqueSums", needs := [6], prop := true },                    -- K0 + 28
  -- (shelves, idempotent semirings, commutative rings without a unit, non-associative rings, star: round 2)
  { name := w!"shelf", lean := w!"Shelf" },                                                                  -- K0 + 29
  { name := w!"rack", lean := w!"Rack", gives := [K0 + 29] },                                                -- K0 + 30
  { name := w!"quandle", lean := w!"Quandle", gives := [K0 + 30] },                                          -- K0 + 31
  { name := w!"idempotent semiring", lean := w!"IdemSemiring", gives := [142, 33], carried := [.add, .mul] }, -- K0 + 32
  { name := w!"idempotent commutative semiring", lean := w!"IdemCommSemiring", gives := [143, K0 + 32], carried := [.add, .mul] }, -- K0 + 33
  { name := w!"Kleene algebra", lean := w!"KleeneAlgebra", gives := [K0 + 32], carried := [.add, .mul] },    -- K0 + 34
  { name := w!"quantale", lean := w!"IsQuantale", needs := [79, 83], prop := true },                         -- K0 + 35
  { name := w!"additive quantale", lean := w!"IsAddQuantale", needs := [215, 83], prop := true },            -- K0 + 36
  { name := w!"non-unital non-associative commutative semiring", lean := w!"NonUnitalNonAssocCommSemiring", gives := [187, K0 + 0], carried := [.add, .mul] }, -- K0 + 37
  { name := w!"non-unital commutative semiring", lean := w!"NonUnitalCommSemiring", gives := [188, K0 + 37], carried := [.add, .mul] }, -- K0 + 38
  { name := w!"non-associative commutative semiring", lean := w!"NonAssocCommSemiring", gives := [189, K0 + 37], carried := [.add, .mul] }, -- K0 + 39
  { name := w!"non-unital non-associative commutative ring", lean := w!"NonUnitalNonAssocCommRing", gives := [190, K0 + 37], carried := [.add, .mul] }, -- K0 + 40
  { name := w!"non-unital commutative ring", lean := w!"NonUnitalCommRing", gives := [191, K0 + 40], carried := [.add, .mul] }, -- K0 + 41
  { name := w!"non-associative commutative ring", lean := w!"NonAssocCommRing", gives := [192, K0 + 40, K0 + 39], carried := [.add, .mul] }, -- K0 + 42
  { name := w!"left pre-Lie ring", lean := w!"LeftPreLieRing", gives := [190], carried := [.add, .mul] },    -- K0 + 43
  { name := w!"right pre-Lie ring", lean := w!"RightPreLieRing", gives := [190], carried := [.add, .mul] },  -- K0 + 44
  { name := w!"Lie-admissible ring", lean := w!"LieAdmissibleRing", gives := [190], carried := [.add, .mul] }, -- K0 + 45
  { name := w!"Jordan", lean := w!"IsJordan", needs := [0], prop := true },                                  -- K0 + 46
  { name := w!"commutative Jordan", lean := w!"IsCommJordan", needs := [K0 + 0], prop := true },             -- K0 + 47
  { name := w!"semireal", lean := w!"IsSemireal", needs := [6, 0, 1, 7], prop := true },                     -- K0 + 48
  { name := w!"star", lean := w!"Star" },                                                                    -- K0 + 49
  { name := w!"involutive star", lean := w!"InvolutiveStar", gives := [K0 + 49] },                           -- K0 + 50
  { name := w!"star multiplication", lean := w!"StarMul", needs := [0], gives := [K0 + 50] },                -- K0 + 51
  { name := w!"trivial star", lean := w!"TrivialStar", needs := [K0 + 49], prop := true },                   -- K0 + 52
  -- (classes of a type over another type of the article)
  { name := w!"torsor", lean := w!"Torsor", args := [.par 1], argNeeds := [4] },                             -- K0 + 53
  { name := w!"additive action", lean := w!"AddAction", args := [.par 1], argNeeds := [167] },               -- K0 + 54
  { name := w!"Lie ring module", lean := w!"LieRingModule", args := [.par 1], needs := [24], argNeeds := [96] }, -- K0 + 55
  { name := w!"injective", lean := w!"Module.Injective", args := [.par 1], needs := [35], argNeeds := [10], prop := true }, -- K0 + 56
  { name := w!"finitely presented", lean := w!"Module.FinitePresentation", args := [.par 1], needs := [35], argNeeds := [10], prop := true }, -- K0 + 57
  { name := w!"stably free", lean := w!"Module.IsStablyFree", args := [.par 1], needs := [35], argNeeds := [10], prop := true }, -- K0 + 58
  { name := w!"central", lean := w!"Algebra.IsCentral", args := [.par 1], needs := [37], argNeeds := [11], prop := true }, -- K0 + 59
  { name := w!"Azumaya", lean := w!"IsAzumaya", args := [.par 1], needs := [37], argNeeds := [11], prop := true }, -- K0 + 60
  { name := w!"simple", lean := w!"LieAlgebra.IsSimple", args := [.par 1], needs := [97], argNeeds := [11], prop := true }, -- K0 + 61
  { name := w!"Killing", lean := w!"LieAlgebra.IsKilling", args := [.par 1], needs := [97], argNeeds := [11], prop := true }, -- K0 + 62
  { name := w!"central radical", lean := w!"LieAlgebra.HasCentralRadical", args := [.par 1], needs := [97], argNeeds := [11], prop := true }, -- K0 + 63
  { name := w!"trivial radical", lean := w!"LieAlgebra.HasTrivialRadical", args := [.par 1], needs := [97], argNeeds := [11], prop := true }, -- K0 + 64
  { name := w!"faithful", lean := w!"FaithfulSMul", args := [.par 1], needs := [178], argNeeds := [4], prop := true }, -- K0 + 65
  { name := w!"transitive", lean := w!"MulAction.IsPretransitive", args := [.par 1], needs := [178], argNeeds := [4], prop := true } -- K0 + 66
  ]
-- «SegB1: constants» `(type, TeX name, Lean name, the classes it needs)`
def table : List (Ty × Codes × Codes × List Ty) := [
  (P ⟶ .prop, w!"\\operatorname{AddUnit}", w!"Leanify.Types.IsAddUnitOf", [cls 167]),                       -- C0 + 0
  (P ⟶ .prop, w!"\\operatorname{LeftRegular}", w!"Leanify.Types.IsLeftRegularOf", [cls 0]),                 -- C0 + 1
  (P ⟶ .prop, w!"\\operatorname{RightRegular}", w!"Leanify.Types.IsRightRegularOf", [cls 0]),               -- C0 + 2
  (P ⟶ .prop, w!"\\operatorname{AddRegular}", w!"Leanify.Types.IsAddRegularOf", [cls 6]),                   -- C0 + 3
  (P ⟶ .prop, w!"\\operatorname{AddLeftRegular}", w!"Leanify.Types.IsAddLeftRegularOf", [cls 6]),           -- C0 + 4
  (P ⟶ .prop, w!"\\operatorname{AddRightRegular}", w!"Leanify.Types.IsAddRightRegularOf", [cls 6]),         -- C0 + 5
  (P ⟶ .prop, w!"\\operatorname{Central}", w!"Leanify.Types.IsMulCentralOf", [cls 0]),                      -- C0 + 6
  (P ⟶ .prop, w!"\\operatorname{AddCentral}", w!"Leanify.Types.IsAddCentralOf", [cls 6]),                   -- C0 + 7
  (P ⟶ .prop, w!"\\operatorname{SumSq}", w!"Leanify.Types.IsSumSqOf", [cls 187]),                           -- C0 + 8
  (P ⟶ .prop, w!"\\operatorname{SumNonzeroSq}", w!"Leanify.Types.IsSumNonzeroSqOf", [cls 187]),             -- C0 + 9
  (P ⟶ .prop, w!"\\operatorname{Primal}", w!"Leanify.Types.IsPrimalOf", [cls 3]),                          -- C0 + 10
  (P ⟶ .prop, w!"\\operatorname{Quasiregular}", w!"Leanify.Types.IsQuasiregularOf", [cls 188]),             -- C0 + 11
  (P ⟶ P ⟶ P ⟶ P, w!"\\operatorname{associator}", w!"Leanify.Types.associatorOf", [cls 190]),               -- C0 + 12
  (P ⟶ P ⟶ P, w!"#1\\triangleleft #2", w!"Leanify.Types.shelfActOf", [cls (K0 + 29)]),                      -- C0 + 13
  (P ⟶ P ⟶ P, w!"#1\\triangleleft^{-1} #2", w!"Leanify.Types.rackInvActOf", [cls (K0 + 30)]),               -- C0 + 14
  (.prop, w!"\\operatorname{Involutory}", w!"Leanify.Types.IsInvolutoryRack", [cls (K0 + 30)]),             -- C0 + 15
  (.prop, w!"\\operatorname{NormalizerCondition}", w!"Leanify.Types.NormalizerConditionOf", [cls 4]),       -- C0 + 16
  (SP ⟶ SP, w!"\\operatorname{C}", w!"Leanify.Types.setCentralizerOf", [cls 0]),                            -- C0 + 17
  (SP, w!"Z^{+}", w!"Leanify.Types.addCenterOf", [cls 6]),                                                  -- C0 + 18
  (SP ⟶ SP, w!"\\operatorname{C}^{+}", w!"Leanify.Types.addCentralizerOf", [cls 6]),                        -- C0 + 19
  (P ⟶ SQ, w!"\\sigma", w!"Leanify.Types.spectrumOf", [cls 11 Q, cls 10, clsOver 37 Q]),                    -- C0 + 20
  (P ⟶ SQ, w!"\\operatorname{quasispectrum}", w!"Leanify.Types.quasispectrumOf", [cls 11 Q, cls 10, clsOver 37 Q]), -- C0 + 21
  (P ⟶ SQ, w!"\\rho", w!"Leanify.Types.resolventSetOf", [cls 11 Q, cls 10, clsOver 37 Q]),                  -- C0 + 22
  (POL ⟶ P, w!"\\operatorname{tc}", w!"Leanify.Types.trailingCoeffOf", [cls 10]),                           -- C0 + 23
  (POL ⟶ .real, w!"\\operatorname{V}", w!"Leanify.Types.signVariationsOf", [cls 10, cls 34]),               -- C0 + 24
  (P ⟶ P ⟶ P ⟶ P, w!"\\operatorname{discrim}", w!"Leanify.Types.discrimOf", [cls 10]),                      -- C0 + 25
  (.real ⟶ .prop, w!"\\operatorname{ExpChar}", w!"Leanify.Types.HasExpChar", [cls 10]),                     -- C0 + 26
  (.real, w!"\\operatorname{expchar}", w!"Leanify.Types.ringExpCharOf", [cls 10])                           -- C0 + 27
  ]
-- «SegB1: nouns of types»
def kinds : List Noun := [
  kind phrase!"commutative magma" phrase!"commutative magmas" [K0 + 0] "a set with a commutative multiplication (Mathlib `CommMagma`)",
  kind phrase!"additive commutative magma" phrase!"additive commutative magmas" [K0 + 1] "a set with a commutative addition (Mathlib `AddCommMagma`)",
  kind phrase!"commutative division monoid" phrase!"commutative division monoids" [K0 + 2] "(Mathlib `DivisionCommMonoid`)",
  kind phrase!"commutative subtraction monoid" phrase!"commutative subtraction monoids" [K0 + 3] "(Mathlib `SubtractionCommMonoid`)",
  kind phrase!"left cancellative semigroup" phrase!"left cancellative semigroups" [K0 + 4] "a semigroup in which `a * b = a * c` gives `b = c` (Mathlib `LeftCancelSemigroup`)",
  kind phrase!"right cancellative semigroup" phrase!"right cancellative semigroups" [K0 + 5] "a semigroup in which `b * a = c * a` gives `b = c` (Mathlib `RightCancelSemigroup`)",
  kind phrase!"left cancellative additive semigroup" phrase!"left cancellative additive semigroups" [K0 + 6] "(Mathlib `AddLeftCancelSemigroup`)",
  kind phrase!"right cancellative additive semigroup" phrase!"right cancellative additive semigroups" [K0 + 7] "(Mathlib `AddRightCancelSemigroup`)",
  kind phrase!"left cancellative additive monoid" phrase!"left cancellative additive monoids" [K0 + 8] "(Mathlib `AddLeftCancelMonoid`)",
  kind phrase!"cancellative additive commutative monoid" phrase!"cancellative additive commutative monoids" [K0 + 9] "(Mathlib `AddCancelCommMonoid`)",
  kind phrase!"semigroup with zero" phrase!"semigroups with zero" [K0 + 10] "a semigroup with an absorbing element `0` (Mathlib `SemigroupWithZero`)",
  kind phrase!"cancellative monoid with zero" phrase!"cancellative monoids with zero" [185, K0 + 11] "a monoid with zero in which a factor other than `0` can be cancelled on either side (Mathlib `MonoidWithZero`, `IsCancelMulZero`)",
  kind phrase!"cancellative commutative monoid with zero" phrase!"cancellative commutative monoids with zero" [203, K0 + 11] "(Mathlib `CommMonoidWithZero`, `IsCancelMulZero`)",
  kind phrase!"left cancellative monoid with zero" phrase!"left cancellative monoids with zero" [185, K0 + 12] "a monoid with zero in which a left factor other than `0` can be cancelled (Mathlib `IsLeftCancelMulZero`)",
  kind phrase!"right cancellative monoid with zero" phrase!"right cancellative monoids with zero" [185, K0 + 13] "(Mathlib `IsRightCancelMulZero`)",
  kind phrase!"torsion-free additive monoid" phrase!"torsion-free additive monoids" [167, K0 + 16] "an additive monoid in which `n • a = n • b` gives `a = b` for every `n ≠ 0` (Mathlib `IsAddTorsionFree`)",
  kind phrase!"torsion-free additive group" phrase!"torsion-free additive groups" [168, K0 + 16] "(Mathlib `AddGroup`, `IsAddTorsionFree`)",
  kind phrase!"torsion-free additive abelian group" phrase!"torsion-free additive abelian groups" [24, K0 + 16] "(Mathlib `AddCommGroup`, `IsAddTorsionFree`)",
  kind phrase!"cyclic additive group" phrase!"cyclic additive groups" [168, K0 + 17] "an additive group generated by one element (Mathlib `IsAddCyclic`)",
  kind phrase!"canonically ordered commutative monoid" phrase!"canonically ordered commutative monoids" [80, 33, 174, K0 + 21] "an ordered commutative monoid in which `a ≤ b` exactly when `b = a * c` for some `c` (Mathlib `CanonicallyOrderedMul`)",
  kind phrase!"ordered cancellative commutative monoid" phrase!"ordered cancellative commutative monoids" [80, 33, K0 + 22] "a commutative monoid with a partial order for which multiplication is monotone and reflects `≤` (Mathlib `IsOrderedCancelMonoid`)",
  kind phrase!"linearly ordered additive commutative monoid with top" phrase!"linearly ordered additive commutative monoids with top" [K0 + 23] "(Mathlib `LinearOrderedAddCommMonoidWithTop`)",
  kind phrase!"linearly ordered additive commutative group with top" phrase!"linearly ordered additive commutative groups with top" [K0 + 24] "the value group of an additive valuation, with `⊤` (Mathlib `LinearOrderedAddCommGroupWithTop`)",
  kind phrase!"shelf" phrase!"shelves" [K0 + 29] "a set with a self-distributive operation `x ◃ y` (Mathlib `Shelf`)",
  kind phrase!"rack" phrase!"racks" [K0 + 30] "a shelf in which every `x ◃ ·` is a bijection (Mathlib `Rack`)",
  kind phrase!"quandle" phrase!"quandles" [K0 + 31] "a rack with `x ◃ x = x` (Mathlib `Quandle`)",
  kind phrase!"idempotent semiring" phrase!"idempotent semirings" [K0 + 32] "a semiring with `a + a = a`, ordered by `a ≤ b ↔ a + b = b` (Mathlib `IdemSemiring`)",
  kind phrase!"idempotent commutative semiring" phrase!"idempotent commutative semirings" [K0 + 33] "(Mathlib `IdemCommSemiring`)",
  kind phrase!"kleene algebra" phrase!"kleene algebras" [K0 + 34] "an idempotent semiring with a star `a∗` (Mathlib `KleeneAlgebra`)",
  kind phrase!"quantale" phrase!"quantales" [79, 83, K0 + 35] "a semigroup that is a complete lattice, with multiplication distributing over arbitrary joins (Mathlib `Semigroup`, `CompleteLattice`, `IsQuantale`)",
  kind phrase!"additive quantale" phrase!"additive quantales" [215, 83, K0 + 36] "(Mathlib `AddSemigroup`, `CompleteLattice`, `IsAddQuantale`)",
  kind phrase!"nonunital nonassociative commutative semiring" phrase!"nonunital nonassociative commutative semirings" [K0 + 37] "(Mathlib `NonUnitalNonAssocCommSemiring`)",
  kind phrase!"nonunital commutative semiring" phrase!"nonunital commutative semirings" [K0 + 38] "`non-unital commutative semiring` (Mathlib `NonUnitalCommSemiring`)",
  kind phrase!"nonassociative commutative semiring" phrase!"nonassociative commutative semirings" [K0 + 39] "(Mathlib `NonAssocCommSemiring`)",
  kind phrase!"nonunital nonassociative commutative ring" phrase!"nonunital nonassociative commutative rings" [K0 + 40] "(Mathlib `NonUnitalNonAssocCommRing`)",
  kind phrase!"nonunital commutative ring" phrase!"nonunital commutative rings" [K0 + 41] "`non-unital commutative ring`: a commutative ring that need not have a `1` (Mathlib `NonUnitalCommRing`)",
  kind phrase!"nonassociative commutative ring" phrase!"nonassociative commutative rings" [K0 + 42] "(Mathlib `NonAssocCommRing`)",
  kind phrase!"left pre-lie ring" phrase!"left pre-lie rings" [K0 + 43] "a non-associative ring whose associator is symmetric in its first two arguments (Mathlib `LeftPreLieRing`)",
  kind phrase!"right pre-lie ring" phrase!"right pre-lie rings" [K0 + 44] "a non-associative ring whose associator is symmetric in its last two arguments (Mathlib `RightPreLieRing`)",
  kind phrase!"lie-admissible ring" phrase!"lie-admissible rings" [K0 + 45] "a non-associative ring whose commutator is a Lie bracket (Mathlib `LieAdmissibleRing`)",
  kind phrase!"jordan ring" phrase!"jordan rings" [190, K0 + 46] "a non-associative ring with the Jordan identities (Mathlib `NonUnitalNonAssocRing`, `IsJordan`)",
  kind phrase!"commutative jordan ring" phrase!"commutative jordan rings" [K0 + 40, K0 + 47] "a commutative non-associative ring with `(a b) a² = a (b a²)` (Mathlib `NonUnitalNonAssocCommRing`, `IsCommJordan`)",
  kind phrase!"set with a star operation" phrase!"sets with a star operation" [K0 + 49] "a set with an operation `star` (Mathlib `Star`)",
  kind phrase!"set with an involutive star operation" phrase!"sets with an involutive star operation" [K0 + 50] "a set with an operation `star` that is its own inverse (Mathlib `InvolutiveStar`)",
  kind phrase!"star semigroup" phrase!"star semigroups" [79, K0 + 51] "a semigroup with an involution `star` that reverses products (Mathlib `Semigroup`, `StarMul`)",
  kind phrase!"star monoid" phrase!"star monoids" [3, K0 + 51] "a monoid with an involution `star` that reverses products (Mathlib `Monoid`, `StarMul`)",
  kindOver phrase!"torsor" phrase!"torsors" [clsOver (K0 + 53) Q] "over a group `G` of the article: a nonempty set on which `G` acts freely and transitively (Mathlib `Torsor G P`)",
  kindOver phrase!"additive action set" phrase!"additive action sets" [clsOver (K0 + 54) Q] "over an additive monoid `G` of the article: a set with an action `g +ᵥ x` of `G` (Mathlib `AddAction G X`)",
  kindOver phrase!"lie ring module" phrase!"lie ring modules" [cls 24, clsOver (K0 + 55) Q] "over a Lie ring `L` of the article: an additive abelian group with a bracket `⁅x, m⁆` (Mathlib `LieRingModule L M`)",
  kindOver phrase!"central algebra" phrase!"central algebras" [cls 10, clsOver 37 Q, clsOver (K0 + 59) Q] "over a commutative ring or a field `K` of the article: its centre is `K` (Mathlib `Algebra.IsCentral K A`)",
  kindOver phrase!"azumaya algebra" phrase!"azumaya algebras" [cls 10, clsOver 37 Q, clsOver (K0 + 60) Q] "over a commutative ring `R` of the article (Mathlib `IsAzumaya R A`)",
  kindOver phrase!"simple lie algebra" phrase!"simple lie algebras" [cls 96, clsOver 97 Q, clsOver (K0 + 61) Q] "over a commutative ring or a field `K` of the article: not abelian, with no ideals but `0` and itself (Mathlib `LieAlgebra.IsSimple K L`)",
  kindOver phrase!"killing lie algebra" phrase!"killing lie algebras" [cls 96, clsOver 97 Q, clsOver (K0 + 62) Q] "over a commutative ring or a field `K` of the article: its Killing form is non-singular (Mathlib `LieAlgebra.IsKilling K L`)",
  kindOver phrase!"faithful action set" phrase!"faithful action sets" [clsOver 178 Q, clsOver (K0 + 65) Q] "over a group `G` of the article: only `1` acts as the identity (Mathlib `FaithfulSMul G X`)",
  kindOver phrase!"transitive action set" phrase!"transitive action sets" [clsOver 178 Q, clsOver (K0 + 66) Q] "over a group `G` of the article: any point is moved to any other (Mathlib `MulAction.IsPretransitive G X`)"
  ]
-- «SegB1: modifiers of nouns of types»
def kindMods : List Modifier := [
  { phrase := phrase!"with commutative multiplication", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 14))),
    doc := "of a set with a multiplication: `a * b = b * a` (Mathlib `IsMulCommutative`)" },
  { phrase := phrase!"with commutative addition", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 15))),
    doc := "of a set with an addition: `a + b = b + a` (Mathlib `IsAddCommutative`)" },
  { phrase := phrase!"with cancellative addition", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 18))),
    doc := "of a set with an addition: a summand can be cancelled on either side (Mathlib `IsCancelAdd`)" },
  { phrase := phrase!"with left cancellative addition", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 19))),
    doc := "of a set with an addition: `a + b = a + c` gives `b = c` (Mathlib `IsLeftCancelAdd`)" },
  { phrase := phrase!"with right cancellative addition", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 20))),
    doc := "of a set with an addition: `b + a = c + a` gives `b = c` (Mathlib `IsRightCancelAdd`)" },
  { phrase := phrase!"with unique products", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 25))),
    doc := "of a set with a multiplication: for any two nonempty finite subsets, some product of an element of each is obtained in one way only (Mathlib `UniqueProds`)" },
  { phrase := phrase!"with unique sums", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 26))),
    doc := "the additive form (Mathlib `UniqueSums`)" },
  { phrase := phrase!"with two unique products", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 27))),
    doc := "of a set with a multiplication: for any two finite subsets, not both singletons, two products are obtained in one way only (Mathlib `TwoUniqueProds`)" },
  { phrase := phrase!"with two unique sums", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 28))),
    doc := "the additive form (Mathlib `TwoUniqueSums`)" },
  kindAdj phrase!"semireal" (K0 + 48) "of a ring: `-1` is not a sum of squares (Mathlib `IsSemireal`)",
  { phrase := phrase!"with trivial star", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 52))),
    doc := "of a set with a star operation: `star a = a` (Mathlib `TrivialStar`)" },
  { phrase := phrase!"involutory", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.constAt (C0 + 15) [P]),
    doc := "of a rack: every `x ◃ ·` is its own inverse (Mathlib `Rack.IsInvolutory`)" },
  { phrase := phrase!"satisfying the normalizer condition", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.constAt (C0 + 16) [P]),
    doc := "of a group: every proper subgroup is a proper subgroup of its normalizer (Mathlib `NormalizerCondition`)" },
  kindNum phrase!"of exponential characteristic $v$" (.app (.constAt (C0 + 26) [P]) (.loc 1))
    "of a ring or a field: `1` in characteristic zero, the characteristic where that is a prime (Mathlib `ExpChar R p`)",
  { phrase := phrase!"injective", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 56) Q)),
    doc := "of a module over a ring: maps into it extend along injective linear maps (Mathlib `Module.Injective R M`)" },
  -- (`finitely presented` of a module is in the modifiers of segment D, after the one of an
  -- algebra: an algebra is a module too, and of two modifiers that fit, the first is read)
  { phrase := phrase!"stably free", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 58) Q)),
    doc := "of a module: its sum with a finitely generated free module is free (Mathlib `Module.IsStablyFree R M`)" },
  { phrase := phrase!"with central radical", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 63) Q)),
    doc := "of a Lie algebra: its radical is its centre (Mathlib `LieAlgebra.HasCentralRadical K L`)" },
  { phrase := phrase!"with trivial radical", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 64) Q)),
    doc := "of a Lie algebra: its radical is `0` (Mathlib `LieAlgebra.HasTrivialRadical K L`)" }
  ]
-- «SegB1: nouns»
def nouns : List Noun := [
  elemNoun phrase!"additive unit" phrase!"additive units" (k1 (C0 + 0)) "of an additive monoid: an element with an additive inverse (Mathlib `IsAddUnit`)",
  elemNoun phrase!"sum of squares" phrase!"sums of squares" (k1 (C0 + 8)) "of a ring or a semiring (Mathlib `IsSumSq`)",
  elemNoun phrase!"sum of nonzero squares" phrase!"sums of nonzero squares" (k1 (C0 + 9)) "of a ring or a semiring: a nonempty sum of squares of elements other than `0` (Mathlib `IsSumNonzeroSq`)"
  ]
-- «SegB1: modifiers»
def mods : List Modifier := [
  elemAdj phrase!"left regular" (k1 (C0 + 1)) "of an element of a set with a multiplication: multiplication by it on the left is injective (Mathlib `IsLeftRegular`)",
  elemAdj phrase!"right regular" (k1 (C0 + 2)) "multiplication by it on the right is injective (Mathlib `IsRightRegular`)",
  elemAdj phrase!"additively regular" (k1 (C0 + 3)) "of an element of a set with an addition: adding it on either side is injective (Mathlib `IsAddRegular`)",
  elemAdj phrase!"additively left regular" (k1 (C0 + 4)) "(Mathlib `IsAddLeftRegular`)",
  elemAdj phrase!"additively right regular" (k1 (C0 + 5)) "(Mathlib `IsAddRightRegular`)",
  elemAdj phrase!"central" (k1 (C0 + 6)) "of an element of a set with a multiplication: it commutes and associates with all elements (Mathlib `IsMulCentral`)",
  elemAdj phrase!"additively central" (k1 (C0 + 7)) "of an element of a set with an addition (Mathlib `IsAddCentral`)",
  elemAdj phrase!"primal" (k1 (C0 + 10)) "of an element of a monoid: where it divides a product `b c`, it is a product of a divisor of `b` and a divisor of `c` (Mathlib `IsPrimal`)",
  elemAdj phrase!"quasiregular" (k1 (C0 + 11)) "of an element of a ring that need not have a `1`: it has an inverse for `x ∘ y = x + y + x y` (Mathlib `IsQuasiregular`)"
  ]
-- «SegB1: notions»
def notions : List Notion := [
  { name := phrase!"associator of $v$, $v$ and $v$", ty := P ⟶ P ⟶ P ⟶ P, value := .constAt (C0 + 12) [P],
    doc := "of three elements of a non-associative ring: `(x y) z - x (y z)` (Mathlib `associator`)" },
  { name := phrase!"shelf action of $v$ on $v$", ty := P ⟶ P ⟶ P, value := .constAt (C0 + 13) [P],
    doc := "of two elements of a shelf, a rack or a quandle (Mathlib `x ◃ y`, `Shelf.act`)" },
  { name := phrase!"inverse shelf action of $v$ on $v$", ty := P ⟶ P ⟶ P, value := .constAt (C0 + 14) [P],
    doc := "of two elements of a rack or a quandle (Mathlib `x ◃⁻¹ y`, `Rack.invAct`)" },
  { name := phrase!"centralizer of $v$", ty := SP ⟶ SP, value := .constAt (C0 + 17) [P],
    doc := "of a subset of a set with a multiplication: the elements that commute with all of it (Mathlib `Set.centralizer`)" },
  { name := phrase!"additive center of $v$", ty := SP ⟶ SP, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 18),
    doc := "of a set with an addition: its additively central elements (Mathlib `Set.addCenter`)" },
  { name := phrase!"additive centralizer of $v$", ty := SP ⟶ SP, value := .constAt (C0 + 19) [P],
    doc := "of a subset of a set with an addition (Mathlib `Set.addCentralizer`)" },
  { name := phrase!"spectrum of $v$ over $v$", ty := P ⟶ SQ ⟶ SQ,
    value := close <| lamT P (fun _ => tt) fun a => lamT SQ (fun _ => tt) fun _ => app (lift (.constAt (C0 + 20) [P, Q])) a,
    doc := "of an element of an algebra over a commutative ring: the scalars `r` for which `r - a` is not a unit (Mathlib `spectrum R a`)" },
  { name := phrase!"quasispectrum of $v$ over $v$", ty := P ⟶ SQ ⟶ SQ,
    value := close <| lamT P (fun _ => tt) fun a => lamT SQ (fun _ => tt) fun _ => app (lift (.constAt (C0 + 21) [P, Q])) a,
    doc := "of an element of an algebra over a commutative ring (Mathlib `quasispectrum R a`)" },
  { name := phrase!"resolvent set of $v$ over $v$", ty := P ⟶ SQ ⟶ SQ,
    value := close <| lamT P (fun _ => tt) fun a => lamT SQ (fun _ => tt) fun _ => app (lift (.constAt (C0 + 22) [P, Q])) a,
    doc := "of an element of an algebra over a commutative ring: the scalars `r` for which `r - a` is a unit (Mathlib `resolventSet R a`)" },
  { name := phrase!"trailing coefficient of $v$", ty := POL ⟶ P, value := .constAt (C0 + 23) [P],
    doc := "of a polynomial: the coefficient of its lowest term (Mathlib `Polynomial.trailingCoeff`)" },
  { name := phrase!"number of sign variations of $v$", ty := POL ⟶ .real, value := .constAt (C0 + 24) [P],
    doc := "of a polynomial over a linearly ordered ring: the sign changes in the sequence of its nonzero coefficients (Mathlib `Polynomial.signVariations`)" },
  { name := phrase!"discriminant of the quadratic with coefficients $v$, $v$ and $v$", ty := P ⟶ P ⟶ P ⟶ P, value := .constAt (C0 + 25) [P],
    doc := "of three elements `a`, `b`, `c` of a ring: `b² - 4 a c` (Mathlib `discrim`)" },
  { name := phrase!"exponential characteristic of $v$", ty := SP ⟶ .real, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 27),
    doc := "of a ring: `1` in characteristic zero, else its characteristic (Mathlib `ringExpChar`)" }
  ]
-- «SegB1: notations»
def methods : List Method := []
end SegB1
#guard SegB1.K0 == SegA1.K0 + SegA1.classes.length
#guard SegB1.C0 == SegA1.C0 + SegA1.table.length

namespace SegC1
/-- The number of the first class of the segment, and of its first constant. -/
def K0 : Nat := 342
def C0 : Nat := 342
-- «SegC1: classes»
def classes : List TyCon := [
  -- (round 1: continuity of operations, order and lattice topologies, properties of spaces,
  -- measurable structures with operations)
  { name := w!"continuous negation", lean := w!"ContinuousNeg", needs := [13, 8], prop := true },             -- K0 + 0
  { name := w!"continuous inversion", lean := w!"ContinuousInv", needs := [13, 2], prop := true },            -- K0 + 1
  { name := w!"continuous subtraction", lean := w!"ContinuousSub", needs := [13, 9], prop := true },          -- K0 + 2
  { name := w!"inversion continuous away from zero", lean := w!"ContinuousInv₀", needs := [7, 2, 13], prop := true }, -- K0 + 3
  { name := w!"separately continuous multiplication", lean := w!"SeparatelyContinuousMul", needs := [13, 0], prop := true }, -- K0 + 4
  { name := w!"separately continuous addition", lean := w!"SeparatelyContinuousAdd", needs := [13, 6], prop := true }, -- K0 + 5
  { name := w!"semitopological ring", lean := w!"IsSemitopologicalRing", needs := [13, 190], prop := true },  -- K0 + 6
  { name := w!"semitopological semiring", lean := w!"IsSemitopologicalSemiring", needs := [13, 187], prop := true }, -- K0 + 7
  { name := w!"closed upper rays", lean := w!"ClosedIciTopology", needs := [13, 32], prop := true },          -- K0 + 8
  { name := w!"closed lower rays", lean := w!"ClosedIicTopology", needs := [13, 32], prop := true },          -- K0 + 9
  { name := w!"continuous joins", lean := w!"ContinuousSup", needs := [13, 81], prop := true },               -- K0 + 10
  { name := w!"continuous meets", lean := w!"ContinuousInf", needs := [13, 81], prop := true },               -- K0 + 11
  { name := w!"topological lattice", lean := w!"TopologicalLattice", needs := [13, 81], gives := [K0 + 10, K0 + 11], prop := true }, -- K0 + 12
  { name := w!"locally path-connected", lean := w!"LocallyPathConnectedSpace", needs := [13], prop := true }, -- K0 + 13
  { name := w!"quasi-separated", lean := w!"QuasiSeparatedSpace", needs := [13], prop := true },              -- K0 + 14
  { name := w!"indiscrete", lean := w!"IndiscreteTopology", needs := [13], prop := true },                    -- K0 + 15
  { name := w!"preconnected", lean := w!"PreconnectedSpace", needs := [13], prop := true },                   -- K0 + 16
  { name := w!"weakly locally compact", lean := w!"WeaklyLocallyCompactSpace", needs := [13], prop := true }, -- K0 + 17
  { name := w!"Alexandrov-discrete", lean := w!"AlexandrovDiscrete", needs := [13], prop := true },           -- K0 + 18
  { name := w!"nontrivial topology", lean := w!"NontrivialTopology", needs := [13], prop := true },           -- K0 + 19
  { name := w!"measurable open sets", lean := w!"OpensMeasurableSpace", needs := [13, 85], prop := true },    -- K0 + 20
  { name := w!"measurable singletons", lean := w!"MeasurableSingletonClass", needs := [85], prop := true },   -- K0 + 21
  { name := w!"countably generated", lean := w!"MeasurableSpace.CountablyGenerated", needs := [85], prop := true }, -- K0 + 22
  { name := w!"measurable addition", lean := w!"MeasurableAdd₂", needs := [85, 6], prop := true },            -- K0 + 23
  { name := w!"measurable multiplication", lean := w!"MeasurableMul₂", needs := [85, 0], prop := true },      -- K0 + 24
  { name := w!"measurable negation", lean := w!"MeasurableNeg", needs := [8, 85], prop := true },             -- K0 + 25
  { name := w!"measurable inversion", lean := w!"MeasurableInv", needs := [2, 85], prop := true },            -- K0 + 26
  { name := w!"measurable translations", lean := w!"MeasurableAdd", needs := [85, 6], prop := true },         -- K0 + 27
  { name := w!"measurable multiplicative translations", lean := w!"MeasurableMul", needs := [85, 0], prop := true }, -- K0 + 28
  -- (round 3: further properties of spaces, measurable spaces and normed structures)
  { name := w!"preirreducible", lean := w!"PreirreducibleSpace", needs := [13], prop := true },               -- K0 + 29
  { name := w!"completely normal", lean := w!"CompletelyNormalSpace", needs := [13], prop := true },          -- K0 + 30
  { name := w!"completely metrizable", lean := w!"TopologicalSpace.IsCompletelyMetrizableSpace", needs := [13], prop := true }, -- K0 + 31
  { name := w!"completely pseudometrizable", lean := w!"TopologicalSpace.IsCompletelyPseudoMetrizableSpace", needs := [13], prop := true }, -- K0 + 32
  { name := w!"topological division ring", lean := w!"IsTopologicalDivisionRing", needs := [55, 13], gives := [87, K0 + 3], prop := true }, -- K0 + 33
  { name := w!"nonarchimedean ring", lean := w!"NonarchimedeanRing", needs := [10, 13], gives := [87], prop := true }, -- K0 + 34
  { name := w!"nonarchimedean additive group", lean := w!"NonarchimedeanAddGroup", needs := [168, 13], gives := [88], prop := true }, -- K0 + 35
  { name := w!"lower topology", lean := w!"Topology.IsLower", needs := [13, 32], prop := true },              -- K0 + 36
  { name := w!"upper topology", lean := w!"Topology.IsUpper", needs := [13, 32], prop := true },              -- K0 + 37
  { name := w!"discrete measurable space", lean := w!"DiscreteMeasurableSpace", needs := [85], prop := true }, -- K0 + 38
  { name := w!"countably separated", lean := w!"MeasurableSpace.CountablySeparated", needs := [85], prop := true }, -- K0 + 39
  { name := w!"separating points", lean := w!"MeasurableSpace.SeparatesPoints", needs := [85], prop := true }, -- K0 + 40
  { name := w!"measurable subtraction", lean := w!"MeasurableSub₂", needs := [85, 9], prop := true },         -- K0 + 41
  { name := w!"multiplicative seminormed group", lean := w!"SeminormedGroup", gives := [4, 197, 25] },        -- K0 + 42
  { name := w!"multiplicative seminormed abelian group", lean := w!"SeminormedCommGroup", gives := [K0 + 42, 5] }, -- K0 + 43
  { name := w!"normed additive group", lean := w!"NormedAddGroup", gives := [168, 15, 25, 210] },             -- K0 + 44
  { name := w!"multiplicative normed abelian group", lean := w!"NormedCommGroup", gives := [K0 + 43, 15] },   -- K0 + 45
  { name := w!"seminormed commutative ring", lean := w!"SeminormedCommRing", gives := [11, 199] },            -- K0 + 46
  { name := w!"non-unital seminormed ring", lean := w!"NonUnitalSeminormedRing", gives := [191, 198] },       -- K0 + 47
  { name := w!"non-unital normed commutative ring", lean := w!"NonUnitalNormedCommRing", gives := [209] },    -- K0 + 48
  { name := w!"non-unital seminormed commutative ring", lean := w!"NonUnitalSeminormedCommRing", gives := [K0 + 47] }, -- K0 + 49
  { name := w!"densely normed field", lean := w!"DenselyNormedField", gives := [39] },                        -- K0 + 50
  { name := w!"unital norm", lean := w!"NormOneClass", needs := [25, 1], prop := true },             -- K0 + 51
  { name := w!"multiplicative norm", lean := w!"NormMulClass", needs := [25, 0], prop := true }]              -- K0 + 52
-- «SegC1: constants» `(type, TeX name, Lean name, the classes it needs)`
def table : List (Ty × Codes × Codes × List Ty) := [
  -- (round 2: properties of subsets and points of a space, notions of subsets, properties of maps)
  (SP ⟶ .prop, w!"\\operatorname{Discrete}", w!"Leanify.Types.IsDiscreteSet", [cls 13]),                       -- C0 + 0
  (SP ⟶ .prop, w!"\\operatorname{Preirreducible}", w!"Leanify.Types.IsPreirreducibleSet", [cls 13]),           -- C0 + 1
  (SP ⟶ .prop, w!"\\operatorname{Separable}", w!"Leanify.Types.IsSeparableSet", [cls 13]),                     -- C0 + 2
  (SP ⟶ .prop, w!"\\operatorname{CountablyCompact}", w!"Leanify.Types.IsCountablyCompactSet", [cls 13]),       -- C0 + 3
  (SP ⟶ .prop, w!"\\operatorname{SeqCompact}", w!"Leanify.Types.IsSeqCompactSet", [cls 13]),                   -- C0 + 4
  (SP ⟶ .prop, w!"\\operatorname{Complete}", w!"Leanify.Types.IsCompleteIn", [cls 144]),                       -- C0 + 5
  (SP ⟶ .prop, w!"\\operatorname{Constructible}", w!"Leanify.Types.IsConstructibleSet", [cls 13]),             -- C0 + 6
  (SP ⟶ .prop, w!"\\operatorname{Retrocompact}", w!"Leanify.Types.IsRetrocompactSet", [cls 13]),               -- C0 + 7
  (SP ⟶ .prop, w!"\\operatorname{StableUnderSpecialization}", w!"Leanify.Types.IsStableUnderSpecialization", [cls 13]), -- C0 + 8
  (SP ⟶ .prop, w!"\\operatorname{StableUnderGeneralization}", w!"Leanify.Types.IsStableUnderGeneralization", [cls 13]), -- C0 + 9
  (P ⟶ P ⟶ .prop, w!"\\operatorname{Joined}", w!"Leanify.Types.JoinedOf", [cls 13]),                           -- C0 + 10
  (P ⟶ SP ⟶ .prop, w!"\\operatorname{GenericPoint}", w!"Leanify.Types.IsGenericPointOf", [cls 13]),            -- C0 + 11
  (P ⟶ SP, w!"\\operatorname{pc}", w!"Leanify.Types.pathComponentOf", [cls 13]),                               -- C0 + 12
  (SP ⟶ SP, w!"\\operatorname{nhdsKer}", w!"Leanify.Types.nhdsKerOf", [cls 13]),                               -- C0 + 13
  (P ⟶ SP, w!"\\operatorname{atom}", w!"Leanify.Types.measurableAtomOf", [cls 85]),                            -- C0 + 14
  (SP ⟶ SP ⟶ .real, w!"d_H", w!"Leanify.Types.hausdorffDistOf", [cls 197]),                                    -- C0 + 15
  (PQ ⟶ SP ⟶ P ⟶ .prop, w!"\\operatorname{ContinuousWithinAt}", w!"Leanify.Types.ContinuousWithinAtOf", [cls 13, cls 13 Q]), -- C0 + 16
  (PQ ⟶ .prop, w!"\\operatorname{LowerSemicontinuous}", w!"Leanify.Types.IsLowerSemicontinuous", [cls 13, cls 32 Q]), -- C0 + 17
  (PQ ⟶ .prop, w!"\\operatorname{UpperSemicontinuous}", w!"Leanify.Types.IsUpperSemicontinuous", [cls 13, cls 32 Q]), -- C0 + 18
  (PQ ⟶ .prop, w!"\\operatorname{LocallyConstant}", w!"Leanify.Types.IsLocallyConstantMap", [cls 13]),         -- C0 + 19
  (PQ ⟶ .prop, w!"\\operatorname{OpenQuotientMap}", w!"Leanify.Types.IsOpenQuotientMapOf", [cls 13, cls 13 Q]), -- C0 + 20
  (PQ ⟶ .prop, w!"\\operatorname{CoveringMap}", w!"Leanify.Types.IsCoveringMapOf", [cls 13, cls 13 Q]),        -- C0 + 21
  (PQ ⟶ .prop, w!"\\operatorname{DenseInducing}", w!"Leanify.Types.IsDenseInducingOf", [cls 13, cls 13 Q]),    -- C0 + 22
  (PQ ⟶ .prop, w!"\\operatorname{DenseEmbedding}", w!"Leanify.Types.IsDenseEmbeddingOf", [cls 13, cls 13 Q]),  -- C0 + 23
  (PQ ⟶ .prop, w!"\\operatorname{Coinducing}", w!"Leanify.Types.IsCoinducingOf", [cls 13, cls 13 Q]),          -- C0 + 24
  (PQ ⟶ .prop, w!"\\operatorname{LocallyLipschitz}", w!"Leanify.Types.IsLocallyLipschitz", [cls 196, cls 196 Q]), -- C0 + 25
  (PQ ⟶ .prop, w!"\\operatorname{SpectralMap}", w!"Leanify.Types.IsSpectralMapOf", [cls 13, cls 13 Q]),        -- C0 + 26
  (PQ ⟶ .prop, w!"\\operatorname{Specializing}", w!"Leanify.Types.IsSpecializingMap", [cls 13, cls 13 Q]),     -- C0 + 27
  (PQ ⟶ .prop, w!"\\operatorname{Generalizing}", w!"Leanify.Types.IsGeneralizingMap", [cls 13, cls 13 Q])]     -- C0 + 28
-- «SegC1: nouns of types»
def kinds : List Noun := [
  kind phrase!"topological additive group" phrase!"topological additive groups" [13, 24, 88] "an additive abelian group with a topology in which addition and negation are continuous (Mathlib `AddCommGroup`, `TopologicalSpace`, `IsTopologicalAddGroup`)",
  kind phrase!"semitopological ring" phrase!"semitopological rings" [13, 10, K0 + 6] "a ring with a topology in which addition and negation are continuous and multiplication is continuous in each variable (Mathlib `IsSemitopologicalRing`)",
  kind phrase!"semitopological semiring" phrase!"semitopological semirings" [13, 142, K0 + 7] "a semiring with a topology in which addition is continuous and multiplication is continuous in each variable (Mathlib `IsSemitopologicalSemiring`)",
  kind phrase!"topological lattice" phrase!"topological lattices" [13, 81, K0 + 12] "a lattice with a topology in which the join and the meet are continuous (Mathlib `TopologicalLattice`)",
  kind phrase!"measurable group" phrase!"measurable groups" [4, 85, K0 + 24, K0 + 26] "a group with a measurable structure in which multiplication and inversion are measurable (Mathlib `MeasurableMul₂`, `MeasurableInv`)",
  kind phrase!"measurable additive group" phrase!"measurable additive groups" [168, 85, K0 + 23, K0 + 25] "an additive group with a measurable structure in which addition and negation are measurable (Mathlib `MeasurableAdd₂`, `MeasurableNeg`)",
  kind phrase!"linearly ordered topological space" phrase!"linearly ordered topological spaces" [13, 34] "a topological space with a linear order (Mathlib `TopologicalSpace`, `LinearOrder`)",
  kind phrase!"topological division ring" phrase!"topological division rings" [13, 55, K0 + 33] "a division ring with a topology in which the ring operations are continuous and inversion is continuous away from zero (Mathlib `IsTopologicalDivisionRing`)",
  kind phrase!"nonarchimedean ring" phrase!"nonarchimedean rings" [13, 10, K0 + 34] "a topological ring in which every neighbourhood of `0` contains an open additive subgroup (Mathlib `NonarchimedeanRing`)",
  kind phrase!"nonarchimedean additive group" phrase!"nonarchimedean additive groups" [13, 24, K0 + 35] "a topological additive group in which every neighbourhood of `0` contains an open subgroup (Mathlib `NonarchimedeanAddGroup`)",
  kind phrase!"discrete measurable space" phrase!"discrete measurable spaces" [85, K0 + 38] "a measurable space in which every set is measurable (Mathlib `DiscreteMeasurableSpace`)",
  kind phrase!"multiplicative seminormed group" phrase!"multiplicative seminormed groups" [K0 + 42] "a group, written multiplicatively, with a seminorm: `dist x y = ‖x / y‖` (Mathlib `SeminormedGroup`)",
  kind phrase!"multiplicative seminormed abelian group" phrase!"multiplicative seminormed abelian groups" [K0 + 43] "(Mathlib `SeminormedCommGroup`)",
  kind phrase!"normed additive group" phrase!"normed additive groups" [K0 + 44] "an additive group, not necessarily commutative, with a norm (Mathlib `NormedAddGroup`)",
  kind phrase!"multiplicative normed abelian group" phrase!"multiplicative normed abelian groups" [K0 + 45] "an abelian group, written multiplicatively, with a norm (Mathlib `NormedCommGroup`)",
  kind phrase!"seminormed commutative ring" phrase!"seminormed commutative rings" [K0 + 46] "(Mathlib `SeminormedCommRing`)",
  kind phrase!"nonunital seminormed ring" phrase!"nonunital seminormed rings" [K0 + 47] "`non-unital seminormed ring`: a ring that need not have a `1`, with a submultiplicative seminorm (Mathlib `NonUnitalSeminormedRing`)",
  kind phrase!"nonunital normed commutative ring" phrase!"nonunital normed commutative rings" [K0 + 48] "`non-unital normed commutative ring` (Mathlib `NonUnitalNormedCommRing`)",
  kind phrase!"nonunital seminormed commutative ring" phrase!"nonunital seminormed commutative rings" [K0 + 49] "`non-unital seminormed commutative ring` (Mathlib `NonUnitalSeminormedCommRing`)",
  kind phrase!"densely normed field" phrase!"densely normed fields" [K0 + 50] "a normed field whose norm takes values in every interval `(x, y)` with `0 ≤ x < y` (Mathlib `DenselyNormedField`)"]
/-- A phrase after a noun of types (`a space $X$ with closed upper rays`, `$X$ has closed upper
rays`): the type has the class `c` too. -/
def kindWith (p : Phrase) (c : Nat) (doc : String) : Modifier :=
  { phrase := p, prenominal := false, ty := .kind 0, doc, pred := .lam (.kind 0) .tt (.inst (cls c)) }
-- «SegC1: modifiers of nouns of types»
def kindMods : List Modifier := [
  kindWith phrase!"with continuous negation" (K0 + 0) "of a topological space with a negation: `x ↦ -x` is continuous (Mathlib `ContinuousNeg`)",
  kindWith phrase!"with continuous inversion" (K0 + 1) "of a topological space with an inverse: `x ↦ x⁻¹` is continuous (Mathlib `ContinuousInv`)",
  kindWith phrase!"with continuous subtraction" (K0 + 2) "of a topological space with a subtraction: `(x, y) ↦ x - y` is continuous (Mathlib `ContinuousSub`)",
  kindWith phrase!"with inversion continuous away from zero" (K0 + 3) "of a topological space with a zero and an inverse: `x ↦ x⁻¹` is continuous at every `x ≠ 0` (Mathlib `ContinuousInv₀`)",
  kindWith phrase!"with separately continuous multiplication" (K0 + 4) "of a topological space with a multiplication: it is continuous in each variable (Mathlib `SeparatelyContinuousMul`)",
  kindWith phrase!"with separately continuous addition" (K0 + 5) "of a topological space with an addition: it is continuous in each variable (Mathlib `SeparatelyContinuousAdd`)",
  kindWith phrase!"with closed upper rays" (K0 + 8) "of a topological space with a preorder: every `[a, ∞)` is closed (Mathlib `ClosedIciTopology`)",
  kindWith phrase!"with closed lower rays" (K0 + 9) "of a topological space with a preorder: every `(-∞, a]` is closed (Mathlib `ClosedIicTopology`)",
  kindWith phrase!"with continuous joins" (K0 + 10) "of a lattice with a topology: `(a, b) ↦ a ⊔ b` is continuous (Mathlib `ContinuousSup`)",
  kindWith phrase!"with continuous meets" (K0 + 11) "of a lattice with a topology: `(a, b) ↦ a ⊓ b` is continuous (Mathlib `ContinuousInf`)",
  kindWith phrase!"with a nontrivial topology" (K0 + 19) "of a topological space: its topology is not the indiscrete one (Mathlib `NontrivialTopology`)",
  kindWith phrase!"with measurable open sets" (K0 + 20) "of a topological space with a measurable structure: every open set is measurable (Mathlib `OpensMeasurableSpace`)",
  kindWith phrase!"with measurable singletons" (K0 + 21) "of a measurable space: every set of one point is measurable (Mathlib `MeasurableSingletonClass`)",
  kindWith phrase!"with measurable addition" (K0 + 23) "of a measurable space with an addition: `(x, y) ↦ x + y` is measurable (Mathlib `MeasurableAdd₂`)",
  kindWith phrase!"with measurable multiplication" (K0 + 24) "of a measurable space with a multiplication: `(x, y) ↦ x y` is measurable (Mathlib `MeasurableMul₂`)",
  kindWith phrase!"with measurable negation" (K0 + 25) "of a measurable space with a negation (Mathlib `MeasurableNeg`)",
  kindWith phrase!"with measurable inversion" (K0 + 26) "of a measurable space with an inverse (Mathlib `MeasurableInv`)",
  kindWith phrase!"with measurable translations" (K0 + 27) "of a measurable space with an addition: `x ↦ c + x` and `x ↦ x + c` are measurable for every `c` (Mathlib `MeasurableAdd`)",
  kindWith phrase!"with measurable multiplicative translations" (K0 + 28) "of a measurable space with a multiplication: `x ↦ c x` and `x ↦ x c` are measurable for every `c` (Mathlib `MeasurableMul`)",
  kindAdj phrase!"locally path-connected" (K0 + 13) "of a topological space: every point has a basis of path-connected neighbourhoods (Mathlib `LocallyPathConnectedSpace`)",
  kindAdj phrase!"locally path connected" (K0 + 13) "(Mathlib `LocallyPathConnectedSpace`)",
  kindAdj phrase!"quasi-separated" (K0 + 14) "of a topological space: the intersection of two compact open sets is compact (Mathlib `QuasiSeparatedSpace`)",
  kindAdj phrase!"indiscrete" (K0 + 15) "of a topological space: only the empty set and the whole space are open (Mathlib `IndiscreteTopology`)",
  kindAdj phrase!"preconnected" (K0 + 16) "of a topological space: it is not the union of two disjoint nonempty open sets; the empty space is preconnected (Mathlib `PreconnectedSpace`)",
  kindAdj phrase!"weakly locally compact" (K0 + 17) "of a topological space: every point has a compact neighbourhood (Mathlib `WeaklyLocallyCompactSpace`)",
  kindAdj phrase!"Alexandrov-discrete" (K0 + 18) "of a topological space: every intersection of open sets is open (Mathlib `AlexandrovDiscrete`)",
  kindAdj phrase!"countably generated" (K0 + 22) "of a measurable space: its measurable sets are generated by countably many sets (Mathlib `MeasurableSpace.CountablyGenerated`)",
  kindAdj phrase!"preirreducible" (K0 + 29) "of a topological space: any two nonempty open sets meet; the empty space is preirreducible (Mathlib `PreirreducibleSpace`)",
  kindAdj phrase!"completely normal" (K0 + 30) "of a topological space: any two sets, each disjoint from the closure of the other, have disjoint neighbourhoods (Mathlib `CompletelyNormalSpace`)",
  kindAdj phrase!"completely metrizable" (K0 + 31) "of a topological space: its topology is that of a complete metric (Mathlib `TopologicalSpace.IsCompletelyMetrizableSpace`)",
  kindAdj phrase!"completely pseudometrizable" (K0 + 32) "of a topological space: its topology is that of a complete pseudometric (Mathlib `TopologicalSpace.IsCompletelyPseudoMetrizableSpace`)",
  kindAdj phrase!"countably separated" (K0 + 39) "of a measurable space: countably many measurable sets separate its points (Mathlib `MeasurableSpace.CountablySeparated`)",
  kindWith phrase!"with the lower topology" (K0 + 36) "of a topological space with a preorder: the topology generated by the complements of the rays `[a, ∞)` (Mathlib `Topology.IsLower`)",
  kindWith phrase!"with the upper topology" (K0 + 37) "of a topological space with a preorder: the topology generated by the complements of the rays `(-∞, a]` (Mathlib `Topology.IsUpper`)",
  kindWith phrase!"with measurable sets separating points" (K0 + 40) "of a measurable space: two points in the same measurable sets are equal (Mathlib `MeasurableSpace.SeparatesPoints`)",
  kindWith phrase!"with measurable subtraction" (K0 + 41) "of a measurable space with a subtraction: `(x, y) ↦ x - y` is measurable (Mathlib `MeasurableSub₂`)",
  kindWith phrase!"with unital norm" (K0 + 51) "of a set with a norm and an element `1`: `‖1‖ = 1` (Mathlib `NormOneClass`)",
  kindWith phrase!"with multiplicative norm" (K0 + 52) "of a set with a norm and a multiplication: `‖a b‖ = ‖a‖ ‖b‖` (Mathlib `NormMulClass`)"]
-- «SegC1: nouns»
def nouns : List Noun := [
  { sing := phrase!"generic point", plural := phrase!"generic points", ty := P, pred := close (lamT P (fun _ => tt) fun _ => tt), needsArg := true,
    arg := some ([w!"of"], SP, close <| lamT SP (fun _ => tt) fun s => lamT P (fun _ => tt) fun x => k2 (C0 + 11) x s),
    doc := "of a subset of a topological space: a point whose closure is the subset (Mathlib `IsGenericPoint`)" },
  -- (nouns, not adjectives: `every compact metric space is complete` is said of the space,
  -- and an adjective of subsets with the word of an adjective of spaces would be read there)
  subsetNoun phrase!"discrete subset" phrase!"discrete subsets" (k1 (C0 + 0)) "of a topological space: its subspace topology is discrete (Mathlib `IsDiscrete`)",
  subsetNoun phrase!"discrete set" phrase!"discrete sets" (k1 (C0 + 0)) "(Mathlib `IsDiscrete`)",
  subsetNoun phrase!"preirreducible subset" phrase!"preirreducible subsets" (k1 (C0 + 1)) "of a topological space: two open sets that meet it meet it in a common point (Mathlib `IsPreirreducible`)",
  subsetNoun phrase!"preirreducible set" phrase!"preirreducible sets" (k1 (C0 + 1)) "(Mathlib `IsPreirreducible`)",
  subsetNoun phrase!"separable subset" phrase!"separable subsets" (k1 (C0 + 2)) "of a topological space: it lies in the closure of a countable set (Mathlib `TopologicalSpace.IsSeparable`)",
  subsetNoun phrase!"separable set" phrase!"separable sets" (k1 (C0 + 2)) "(Mathlib `TopologicalSpace.IsSeparable`)",
  subsetNoun phrase!"complete set" phrase!"complete sets" (k1 (C0 + 5)) "of a uniform space, such as a metric space: every Cauchy filter on it converges in it (Mathlib `IsComplete`); `complete subset` is the same of a metric space",
  mapNoun phrase!"open quotient map" phrase!"open quotient maps" (kk1 (C0 + 20)) "of topological spaces: surjective, continuous and open (Mathlib `IsOpenQuotientMap`)",
  mapNoun phrase!"covering map" phrase!"covering maps" (kk1 (C0 + 21)) "of topological spaces: every point of the codomain has a neighbourhood that is evenly covered (Mathlib `IsCoveringMap`)",
  mapNoun phrase!"dense embedding" phrase!"dense embeddings" (kk1 (C0 + 23)) "of topological spaces: an embedding with dense range (Mathlib `IsDenseEmbedding`)",
  mapNoun phrase!"spectral map" phrase!"spectral maps" (kk1 (C0 + 26)) "of topological spaces: continuous, and the preimage of a compact open set is compact (Mathlib `IsSpectralMap`)"]
-- «SegC1: modifiers»
def mods : List Modifier := [
  preS phrase!"countably compact" (k1 (C0 + 3)) "of a subset of a topological space: every countable open cover has a finite subcover (Mathlib `IsCountablyCompact`)",
  preS phrase!"sequentially compact" (k1 (C0 + 4)) "of a subset of a topological space: every sequence in it has a subsequence that converges in it (Mathlib `IsSeqCompact`)",
  preS phrase!"constructible" (k1 (C0 + 6)) "of a subset of a topological space: a finite Boolean combination of retrocompact open sets (Mathlib `Topology.IsConstructible`)",
  preS phrase!"retrocompact" (k1 (C0 + 7)) "of a subset of a topological space: its intersection with every compact open set is compact (Mathlib `IsRetrocompact`)",
  { phrase := phrase!"stable under specialization", prenominal := false, ty := SP, pred := setP (k1 (C0 + 8)),
    doc := "of a subset of a topological space: with a point, every specialization of it (Mathlib `StableUnderSpecialization`)" },
  { phrase := phrase!"stable under generalization", prenominal := false, ty := SP, pred := setP (k1 (C0 + 9)),
    doc := "of a subset of a topological space: with a point, every point that specializes to it (Mathlib `StableUnderGeneralization`)" },
  { phrase := phrase!"joined to $v$ by a path", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun b => lamT P (fun _ => tt) fun a => k2 (C0 + 10) a b,
    doc := "of two points of a topological space: there is a path from the one to the other (Mathlib `Joined`)" },
  { phrase := phrase!"continuous at $v$ within $v$", prenominal := false, ty := PQ,
    pred := close <| lamT P (fun _ => tt) fun x => lamT SP (fun _ => tt) fun a => lamT PQ (fun _ => tt) fun f => app (kk2 (C0 + 16) f a) x,
    doc := "of a map between topological spaces, a point and a set of its domain: `f` tends to `f x` along the set (Mathlib `ContinuousWithinAt`)" },
  mapAdj phrase!"lower semicontinuous" (kk1 (C0 + 17)) "of a map from a topological space to an ordered set (Mathlib `LowerSemicontinuous`)",
  mapAdj phrase!"upper semicontinuous" (kk1 (C0 + 18)) "of a map from a topological space to an ordered set (Mathlib `UpperSemicontinuous`)",
  mapAdj phrase!"locally constant" (kk1 (C0 + 19)) "of a map on a topological space: every point has a neighbourhood on which it is constant (Mathlib `IsLocallyConstant`)",
  mapAdj phrase!"dense inducing" (kk1 (C0 + 22)) "of a map between topological spaces: inducing, with dense range (Mathlib `IsDenseInducing`)",
  mapAdj phrase!"coinducing" (kk1 (C0 + 24)) "of a map between topological spaces: a set of the codomain is open exactly when its preimage is (Mathlib `Topology.IsCoinducing`)",
  mapAdj phrase!"locally Lipschitz" (kk1 (C0 + 25)) "of a map between (pseudo)metric spaces: Lipschitz on a neighbourhood of every point (Mathlib `LocallyLipschitz`)",
  mapAdj phrase!"specializing" (kk1 (C0 + 27)) "of a map between topological spaces: specializations lift along it (Mathlib `SpecializingMap`)",
  mapAdj phrase!"generalizing" (kk1 (C0 + 28)) "of a map between topological spaces: generalizations lift along it (Mathlib `GeneralizingMap`)"]
-- «SegC1: notions»
def notions : List Notion := [
  { name := phrase!"path component of $v$", ty := P ⟶ SP, value := .constAt (C0 + 12) [P],
    doc := "of a point of a topological space: the points joined to it by a path (Mathlib `pathComponent`)" },
  { name := phrase!"neighbourhood kernel of $v$", ty := SP ⟶ SP, value := .constAt (C0 + 13) [P],
    doc := "of a subset of a topological space: the intersection of its neighbourhoods (Mathlib `nhdsKer`)" },
  { name := phrase!"neighborhood kernel of $v$", ty := SP ⟶ SP, value := .constAt (C0 + 13) [P],
    doc := "(Mathlib `nhdsKer`)" },
  { name := phrase!"measurable atom of $v$", ty := P ⟶ SP, value := .constAt (C0 + 14) [P],
    doc := "of a point of a measurable space: the intersection of the measurable sets that contain it (Mathlib `measurableAtom`)" },
  { name := phrase!"Hausdorff distance between $v$ and $v$", ty := SP ⟶ SP ⟶ .real, value := .constAt (C0 + 15) [P],
    doc := "of two subsets of a (pseudo)metric space; `0` where it is infinite (Mathlib `Metric.hausdorffDist`)" }]
-- «SegC1: notations»
def methods : List Method := []
end SegC1
#guard SegC1.K0 == SegB1.K0 + SegB1.classes.length
#guard SegC1.C0 == SegB1.C0 + SegB1.table.length

namespace SegD1
/-- The number of the first class of the segment, and of its first constant. -/
def K0 : Nat := 395
def C0 : Nat := 371
-- «SegD1: classes»
def classes : List TyCon := [
  -- (algebras and extensions over a ring or a field of the article)
  { name := w!"integral algebra", lean := w!"Algebra.IsIntegral", args := [.par 1], needs := [37], argNeeds := [11], prop := true },                 -- K0 + 0
  { name := w!"separable algebra", lean := w!"Algebra.IsSeparable", args := [.par 1], needs := [37], argNeeds := [11], prop := true },               -- K0 + 1
  { name := w!"algebra of finite type", lean := w!"Algebra.FiniteType", args := [.par 1], needs := [37], argNeeds := [11], prop := true },           -- K0 + 2
  { name := w!"finitely presented algebra", lean := w!"Algebra.FinitePresentation", args := [.par 1], needs := [37], argNeeds := [11], prop := true }, -- K0 + 3
  { name := w!"algebra essentially of finite type", lean := w!"Algebra.EssFiniteType", args := [.par 1], needs := [11, 37], argNeeds := [11], prop := true }, -- K0 + 4
  { name := w!"formally unramified algebra", lean := w!"Algebra.FormallyUnramified", args := [.par 1], needs := [11, 37], argNeeds := [11], prop := true }, -- K0 + 5
  { name := w!"formally smooth algebra", lean := w!"Algebra.FormallySmooth", args := [.par 1], needs := [11, 37], argNeeds := [11], prop := true },  -- K0 + 6
  { name := w!"formally etale algebra", lean := w!"Algebra.FormallyEtale", args := [.par 1], needs := [11, 37], argNeeds := [11], prop := true },    -- K0 + 7
  { name := w!"etale algebra", lean := w!"Algebra.Etale", args := [.par 1], needs := [11, 37], argNeeds := [11], prop := true },                     -- K0 + 8
  { name := w!"smooth algebra", lean := w!"Algebra.Smooth", args := [.par 1], needs := [11, 37], argNeeds := [11], prop := true },                   -- K0 + 9
  { name := w!"unramified algebra", lean := w!"Algebra.Unramified", args := [.par 1], needs := [11, 37], argNeeds := [11], prop := true },           -- K0 + 10
  { name := w!"quasi-finite algebra", lean := w!"Algebra.QuasiFinite", args := [.par 1], needs := [11, 37], argNeeds := [11], prop := true },        -- K0 + 11
  { name := w!"transcendental algebra", lean := w!"Algebra.Transcendental", args := [.par 1], needs := [37], argNeeds := [11], prop := true },       -- K0 + 12
  { name := w!"purely inseparable extension", lean := w!"IsPurelyInseparable", args := [.par 1], needs := [37], argNeeds := [11], prop := true },    -- K0 + 13
  { name := w!"Galois extension", lean := w!"IsGalois", args := [.par 1], needs := [12, 37], argNeeds := [12], prop := true },                       -- K0 + 14
  { name := w!"normal extension", lean := w!"Normal", args := [.par 1], needs := [12, 37], argNeeds := [12], prop := true },                         -- K0 + 15
  { name := w!"fraction ring", lean := w!"IsFractionRing", args := [.par 1], needs := [11, 37], argNeeds := [11], prop := true },                    -- K0 + 16
  { name := w!"algebraic closure", lean := w!"IsAlgClosure", args := [.par 1], needs := [12, 37, 126], argNeeds := [11], prop := true },             -- K0 + 17
  { name := w!"separable closure", lean := w!"IsSepClosure", args := [.par 1], needs := [12, 37], argNeeds := [12], prop := true },                  -- K0 + 18
  { name := w!"Hopf algebra", lean := w!"HopfAlgebra", args := [.par 1], needs := [10], argNeeds := [11], gives := [236] },                          -- K0 + 19
  { name := w!"cocommutative coalgebra", lean := w!"Coalgebra.IsCocomm", args := [.par 1], needs := [235], argNeeds := [11], prop := true }, -- K0 + 20
  -- (modules over a ring of the article)
  { name := w!"simple module", lean := w!"IsSimpleModule", args := [.par 1], needs := [35], argNeeds := [10], prop := true },                        -- K0 + 21
  { name := w!"semisimple module", lean := w!"IsSemisimpleModule", args := [.par 1], needs := [35], argNeeds := [10], prop := true },                -- K0 + 22
  { name := w!"faithfully flat module", lean := w!"Module.FaithfullyFlat", args := [.par 1], needs := [35], argNeeds := [11], prop := true },        -- K0 + 23
  { name := w!"invertible module", lean := w!"Module.Invertible", args := [.par 1], needs := [35], argNeeds := [11], prop := true },                 -- K0 + 24
  { name := w!"reflexive module", lean := w!"Module.IsReflexive", args := [.par 1], needs := [35], argNeeds := [11], prop := true },                 -- K0 + 25
  -- (rings)
  { name := w!"strong rank condition", lean := w!"StrongRankCondition", needs := [10], prop := true },                                              -- K0 + 26
  { name := w!"rank condition", lean := w!"RankCondition", needs := [10], prop := true },                                                           -- K0 + 27
  { name := w!"invariant basis number", lean := w!"InvariantBasisNumber", needs := [10], prop := true },                                            -- K0 + 28
  { name := w!"Orzech property", lean := w!"OrzechProperty", needs := [10], prop := true },                                                         -- K0 + 29
  { name := w!"finite quotients", lean := w!"Ring.HasFiniteQuotients", needs := [11], prop := true },                                               -- K0 + 30
  { name := w!"Krull dimension at most one", lean := w!"Ring.DimensionLEOne", needs := [11], prop := true },                                        -- K0 + 31
  { name := w!"Dedekind ring", lean := w!"IsDedekindRing", needs := [11], prop := true },                                                           -- K0 + 32
  { name := w!"semiprimary", lean := w!"IsSemiprimaryRing", needs := [10], prop := true },                                                          -- K0 + 33
  { name := w!"Henselian local ring", lean := w!"HenselianLocalRing", needs := [11], gives := [49], prop := true },                                 -- K0 + 34
  { name := w!"real closed", lean := w!"IsRealClosed", needs := [12], prop := true },                                                               -- K0 + 35
  { name := w!"totally real", lean := w!"NumberField.IsTotallyReal", needs := [12], prop := true },                                                 -- K0 + 36
  { name := w!"totally complex", lean := w!"NumberField.IsTotallyComplex", needs := [12], prop := true },                                           -- K0 + 37
  { name := w!"regular ring", lean := w!"IsRegularRing", needs := [11], prop := true },                                                             -- K0 + 38
  -- (groups and monoids)
  { name := w!"perfect group", lean := w!"Group.IsPerfect", needs := [4], prop := true },                                                           -- K0 + 39
  { name := w!"Z-group", lean := w!"IsZGroup", needs := [4], prop := true },                                                                        -- K0 + 40
  { name := w!"residually finite", lean := w!"Group.ResiduallyFinite", needs := [4], prop := true },                                                -- K0 + 41
  { name := w!"residually finite additive group", lean := w!"AddGroup.ResiduallyFinite", needs := [168], prop := true },                            -- K0 + 42
  { name := w!"virtually cyclic", lean := w!"Group.IsVirtuallyCyclic", needs := [4], prop := true },                                                -- K0 + 43
  { name := w!"simple additive group", lean := w!"IsSimpleAddGroup", needs := [168], prop := true },                                                -- K0 + 44
  { name := w!"nilpotent additive group", lean := w!"AddGroup.IsNilpotent", needs := [168], prop := true },                                         -- K0 + 45
  { name := w!"finitely generated monoid", lean := w!"Monoid.FG", needs := [3], prop := true },                                                     -- K0 + 46
  { name := w!"finitely generated additive monoid", lean := w!"AddMonoid.FG", needs := [167], prop := true },                                       -- K0 + 47
  { name := w!"preprimitive action", lean := w!"MulAction.IsPreprimitive", args := [.par 1], needs := [178], argNeeds := [4], prop := true }         -- K0 + 48
]
-- «SegD1: constants» `(type, TeX name, Lean name, the classes it needs)`
def table : List (Ty × Codes × Codes × List Ty) := [
  (P ⟶ .prop, w!"\\operatorname{Integral}", w!"Leanify.Types.IsIntegralOver", [cls 11 Q, cls 10, clsOver 37 Q]),             -- C0 + 0
  (P ⟶ .prop, w!"\\operatorname{SeparableElement}", w!"Leanify.Types.IsSeparableOver", [cls 11 Q, cls 10, clsOver 37 Q]),    -- C0 + 1
  (.real, w!"\\operatorname{sepdeg}", w!"Leanify.Types.finSepDegreeOf", [cls 12 Q, cls 12, clsOver 37 Q]),                   -- C0 + 2
  (.real, w!"\\operatorname{insepdeg}", w!"Leanify.Types.finInsepDegreeOf", [cls 12 Q, cls 12, clsOver 37 Q]),               -- C0 + 3
  (P ⟶ .prop, w!"\\operatorname{GroupLike}", w!"Leanify.Types.IsGroupLikeOver", [cls 11 Q, cls 24, clsOver 35 Q, clsOver 235 Q]), -- C0 + 4
  -- (modules, matrices and polynomials)
  (PQ ⟶ P ⟶ P ⟶ Q, w!"\\operatorname{polar}", w!"Leanify.Types.polarOf", [cls 24, cls 24 Q]),                                 -- C0 + 5
  (MAT ⟶ P, w!"\\operatorname{perm}", w!"Leanify.Types.permanentOf", [cls 11, cls 182 Q, cls 183 Q]),                         -- C0 + 6
  (POL ⟶ POL ⟶ POL, w!"W", w!"Leanify.Types.wronskianOf", [cls 11]),                                                           -- C0 + 7
  (POL ⟶ P ⟶ POL, w!"\\operatorname{scaleRoots}", w!"Leanify.Types.scaleRootsOf", [cls 10]),                                   -- C0 + 8
  (POL ⟶ POL, w!"\\operatorname{integralNormalization}", w!"Leanify.Types.integralNormalizationOf", [cls 10]),                 -- C0 + 9
  -- (groups and monoids)
  (.real, w!"\\operatorname{nilpotencyClass}", w!"Leanify.Types.nilpotencyClassOf", [cls 4]),                                  -- C0 + 10
  (.real, w!"\\operatorname{addNilpotencyClass}", w!"Leanify.Types.addNilpotencyClassOf", [cls 168]),                          -- C0 + 11
  (.real, w!"\\exp", w!"Leanify.Types.exponentOf", [cls 3]),                                                                   -- C0 + 12
  (.real, w!"\\exp", w!"Leanify.Types.addExponentOf", [cls 167]),                                                              -- C0 + 13
  (P ⟶ .real, w!"\\operatorname{addOrder}", w!"Leanify.Types.addOrderOfElem", [cls 167]),                                      -- C0 + 14
  (P ⟶ .prop, w!"\\operatorname{FiniteAddOrder}", w!"Leanify.Types.IsOfFinAddOrderElem", [cls 167]),                           -- C0 + 15
  (P ⟶ P ⟶ .real, w!"\\operatorname{multiplicity}", w!"Leanify.Types.multiplicityOf", [cls 3]),                                -- C0 + 16
  (P ⟶ P ⟶ .prop, w!"\\operatorname{FiniteMultiplicity}", w!"Leanify.Types.FiniteMultiplicityOf", [cls 3]),                    -- C0 + 17
  (SP, w!"\\operatorname{commutatorSet}", w!"Leanify.Types.commutatorSetOf", [cls 4]),                                         -- C0 + 18
  (SP, w!"\\operatorname{addCommutatorSet}", w!"Leanify.Types.addCommutatorSetOf", [cls 168]),                                 -- C0 + 19
  (SP, w!"\\operatorname{nonunits}", w!"Leanify.Types.nonunitsOf", [cls 3]),                                                   -- C0 + 20
  (SP ⟶ .prop, w!"\\operatorname{Block}", w!"Leanify.Types.IsBlockOf", [cls 4 Q, clsOver 178 Q]),                              -- C0 + 21
  (SP, w!"\\operatorname{Fix}", w!"Leanify.Types.fixedPointsOf", [cls 4 Q, clsOver 178 Q])                                     -- C0 + 22
]
-- «SegD1: nouns of types»
def kinds : List Noun := [
  { kindOf phrase!"extension" phrase!"extensions" [cls 12, clsOver 37 Q] "of a field `K` of the article: a field with `K` in it, `an extension $L$ of $K$` (Mathlib `Field L`, `Algebra K L`)" with arg := some ([w!"of", w!"over"], .kind 1, .tt) },
  { kindOf phrase!"field extension" phrase!"field extensions" [cls 12, clsOver 37 Q] "as `extension`" with arg := some ([w!"of", w!"over"], .kind 1, .tt) },
  { kindOf phrase!"finite extension" phrase!"finite extensions" [cls 12, clsOver 37 Q, clsOver 36 Q] "of a field `K` of the article: an extension that is finite-dimensional over `K` (Mathlib `Module.Finite K L`)" with arg := some ([w!"of", w!"over"], .kind 1, .tt) },
  { kindOf phrase!"finite field extension" phrase!"finite field extensions" [cls 12, clsOver 37 Q, clsOver 36 Q] "as `finite extension`" with arg := some ([w!"of", w!"over"], .kind 1, .tt) },
  { kindOf phrase!"fraction field" phrase!"fraction fields" [cls 12, clsOver 37 Q, clsOver (K0 + 16) Q] "of a commutative ring `R` of the article: a field in which every element is a quotient of elements of `R` (Mathlib `IsFractionRing R K`)" with arg := some ([w!"of", w!"over"], .kind 1, .tt) },
  { kindOf phrase!"field of fractions" phrase!"fields of fractions" [cls 12, clsOver 37 Q, clsOver (K0 + 16) Q] "as `fraction field`" with arg := some ([w!"of", w!"over"], .kind 1, .tt) },
  { kindOf phrase!"algebraic closure" phrase!"algebraic closures" [cls 12, clsOver 37 Q, clsOver 126 Q, clsOver (K0 + 17) Q] "of a field `K` of the article: an algebraically closed field that is algebraic over `K` (Mathlib `IsAlgClosure K L`)" with arg := some ([w!"of", w!"over"], .kind 1, .tt) },
  { kindOf phrase!"separable closure" phrase!"separable closures" [cls 12, clsOver 37 Q, clsOver (K0 + 18) Q] "of a field `K` of the article: a separably closed field that is separable over `K` (Mathlib `IsSepClosure K L`)" with arg := some ([w!"of", w!"over"], .kind 1, .tt) },
  { kindOf phrase!"finite galois extension" phrase!"finite galois extensions" [cls 12, clsOver 37 Q, clsOver 36 Q, clsOver (K0 + 14) Q] "of a field `K` of the article: a Galois extension that is finite-dimensional over `K`" with arg := some ([w!"of", w!"over"], .kind 1, .tt) },
  kindOver phrase!"hopf algebra" phrase!"hopf algebras" [cls 10, clsOver (K0 + 19) Q] "over a commutative ring `R` of the article: a bialgebra with an antipode (Mathlib `HopfAlgebra R A`)",
  kind phrase!"dedekind ring" phrase!"dedekind rings" [11, K0 + 32] "a commutative ring that is noetherian, of Krull dimension at most one and integrally closed in its ring of fractions (Mathlib `IsDedekindRing`)",
  kind phrase!"henselian local ring" phrase!"henselian local rings" [11, K0 + 34] "a local ring in which simple roots of monic polynomials lift from the residue field (Mathlib `HenselianLocalRing`)",
  kind phrase!"real closed field" phrase!"real closed fields" [12, K0 + 35] "(Mathlib `IsRealClosed`)",
  kind phrase!"z-group" phrase!"z-groups" [4, K0 + 40] "a group all of whose Sylow subgroups are cyclic (Mathlib `IsZGroup`)"
]
-- «SegD1: modifiers of nouns of types»
def kindMods : List Modifier := [
  { phrase := phrase!"integral", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 0) Q)),
    doc := "of an algebra over a commutative ring: every element is a root of a monic polynomial over the ring (Mathlib `Algebra.IsIntegral R A`)" },
  { phrase := phrase!"separable", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 1) Q)),
    doc := "of an algebra or an extension: the minimal polynomial of every element is separable (Mathlib `Algebra.IsSeparable K L`)" },
  { phrase := phrase!"of finite type", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 2) Q)),
    doc := "of an algebra: finitely generated as an algebra (Mathlib `Algebra.FiniteType R A`)" },
  { phrase := phrase!"finitely generated", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 2) Q)),
    doc := "of an algebra: as `of finite type` (Mathlib `Algebra.FiniteType R A`)" },
  { phrase := phrase!"finitely presented", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 3) Q)),
    doc := "of an algebra: a quotient of a polynomial ring in finitely many variables by a finitely generated ideal (Mathlib `Algebra.FinitePresentation R A`)" },
  -- (of a module, from segment B: after the one of an algebra, which is a module too)
  { phrase := phrase!"finitely presented", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (SegB1.K0 + 57) Q)),
    doc := "of a module: finitely many generators with finitely many relations (Mathlib `Module.FinitePresentation R M`)" },
  { phrase := phrase!"essentially of finite type", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 4) Q)),
    doc := "of a commutative algebra: a localization of an algebra of finite type (Mathlib `Algebra.EssFiniteType R A`)" },
  { phrase := phrase!"formally unramified", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 5) Q)),
    doc := "of a commutative algebra (Mathlib `Algebra.FormallyUnramified R A`)" },
  { phrase := phrase!"formally smooth", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 6) Q)),
    doc := "of a commutative algebra (Mathlib `Algebra.FormallySmooth R A`)" },
  { phrase := phrase!"formally etale", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 7) Q)),
    doc := "of a commutative algebra, also `formally étale` (Mathlib `Algebra.FormallyEtale R A`)" },
  { phrase := phrase!"formally étale", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 7) Q)),
    doc := "as `formally etale`" },
  { phrase := phrase!"etale", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 8) Q)),
    doc := "of a commutative algebra, also `étale`: formally étale and finitely presented (Mathlib `Algebra.Etale R A`)" },
  { phrase := phrase!"étale", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 8) Q)),
    doc := "as `etale`" },
  { phrase := phrase!"smooth", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 9) Q)),
    doc := "of a commutative algebra: formally smooth and finitely presented (Mathlib `Algebra.Smooth R A`)" },
  { phrase := phrase!"unramified", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 10) Q)),
    doc := "of a commutative algebra: formally unramified and of finite type (Mathlib `Algebra.Unramified R A`)" },
  { phrase := phrase!"quasi-finite", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 11) Q)),
    doc := "of a commutative algebra (Mathlib `Algebra.QuasiFinite R A`)" },
  { phrase := phrase!"transcendental", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 12) Q)),
    doc := "of an algebra: some element is transcendental over the ring (Mathlib `Algebra.Transcendental R A`)" },
  { phrase := phrase!"purely inseparable", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 13) Q)),
    doc := "of an algebra or an extension: integral, and only the elements of the base are separable (Mathlib `IsPurelyInseparable K L`)" },
  { phrase := phrase!"galois", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 14) Q)),
    doc := "of an extension of fields: normal and separable (Mathlib `IsGalois K L`)" },
  { phrase := phrase!"normal", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 15) Q)),
    doc := "of an extension of fields: algebraic, and the minimal polynomial of every element splits (Mathlib `Normal K L`)" },
  { phrase := phrase!"cocommutative", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 20) Q)),
    doc := "of a coalgebra (Mathlib `Coalgebra.IsCocomm R A`)" },
  { phrase := phrase!"simple", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 21) Q)),
    doc := "of a module: it has exactly two submodules (Mathlib `IsSimpleModule R M`)" },
  { phrase := phrase!"semisimple", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 22) Q)),
    doc := "of a module: every submodule has a complement (Mathlib `IsSemisimpleModule R M`)" },
  { phrase := phrase!"faithfully flat", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 23) Q)),
    doc := "of a module over a commutative ring (Mathlib `Module.FaithfullyFlat R M`)" },
  { phrase := phrase!"invertible", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 24) Q)),
    doc := "of a module over a commutative ring: its tensor product with its dual is the ring (Mathlib `Module.Invertible R M`)" },
  { phrase := phrase!"reflexive", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 25) Q)),
    doc := "of a module over a commutative ring: the map to its double dual is bijective (Mathlib `Module.IsReflexive R M`)" },
  { phrase := phrase!"with the strong rank condition", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 26))),
    doc := "of a ring: an injective linear map `Rⁿ → Rᵐ` has `n ≤ m` (Mathlib `StrongRankCondition`)" },
  { phrase := phrase!"with the rank condition", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 27))),
    doc := "of a ring: a surjective linear map `Rⁿ → Rᵐ` has `m ≤ n` (Mathlib `RankCondition`)" },
  { phrase := phrase!"with invariant basis number", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 28))),
    doc := "of a ring: `Rⁿ ≃ Rᵐ` only for `n = m` (Mathlib `InvariantBasisNumber`)" },
  { phrase := phrase!"with the orzech property", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 29))),
    doc := "of a ring: a surjective linear map from a submodule of a finitely generated module onto the module is injective (Mathlib `OrzechProperty`)" },
  { phrase := phrase!"with finite quotients", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 30))),
    doc := "of a commutative ring: the quotient by every nonzero ideal is finite (Mathlib `Ring.HasFiniteQuotients`)" },
  { phrase := phrase!"of krull dimension at most one", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 31))),
    doc := "of a commutative ring: every nonzero prime ideal is maximal (Mathlib `Ring.DimensionLEOne`)" },
  kindAdj phrase!"semiprimary" (K0 + 33) "of a ring: its Jacobson radical is nilpotent and the quotient by it is semisimple (Mathlib `IsSemiprimaryRing`)",
  kindAdj phrase!"henselian" (K0 + 34) "of a local ring (Mathlib `HenselianLocalRing`)",
  kindAdj phrase!"real closed" (K0 + 35) "of a field (Mathlib `IsRealClosed`)",
  kindAdj phrase!"totally real" (K0 + 36) "of a number field: every infinite place is real (Mathlib `NumberField.IsTotallyReal`)",
  kindAdj phrase!"totally complex" (K0 + 37) "of a number field: every infinite place is complex (Mathlib `NumberField.IsTotallyComplex`)",
  kindAdj phrase!"regular" (K0 + 38) "of a commutative ring: noetherian, with every localization at a prime a regular local ring (Mathlib `IsRegularRing`)",
  kindAdj phrase!"perfect" (K0 + 39) "of a group: it is its own commutator subgroup (Mathlib `Group.IsPerfect`)",
  kindAdj phrase!"residually finite" (K0 + 41) "of a group: the finite-index normal subgroups meet in the identity (Mathlib `Group.ResiduallyFinite`)",
  kindAdj phrase!"residually finite" (K0 + 42) "of an additive group (Mathlib `AddGroup.ResiduallyFinite`)",
  kindAdj phrase!"virtually cyclic" (K0 + 43) "of a group: a cyclic subgroup has finite index (Mathlib `Group.IsVirtuallyCyclic`)",
  kindAdj phrase!"simple" (K0 + 44) "of an additive group (Mathlib `IsSimpleAddGroup`)",
  kindAdj phrase!"nilpotent" (K0 + 45) "of an additive group (Mathlib `AddGroup.IsNilpotent`)",
  kindAdj phrase!"finitely generated" (K0 + 46) "of a monoid (Mathlib `Monoid.FG`)",
  kindAdj phrase!"finitely generated" (K0 + 47) "of an additive monoid (Mathlib `AddMonoid.FG`)",
  { phrase := phrase!"preprimitive", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 48) Q)),
    doc := "of a set with an action of a group: the action is transitive and has only trivial blocks (Mathlib `MulAction.IsPreprimitive G X`)" }
]
-- «SegD1: nouns»
def nouns : List Noun := [
  subsetNoun phrase!"block" phrase!"blocks" (kk1 (C0 + 21)) "of a set with an action of a group: a subset whose translates are equal to it or disjoint from it (Mathlib `MulAction.IsBlock G B`)"
]
-- «SegD1: modifiers»
def mods : List Modifier := [
  { phrase := phrase!"integral over $v$", prenominal := false, ty := P,
    pred := close <| lamT SQ (fun _ => tt) fun _ => lamT P (fun _ => tt) fun x => app (lift (.constAt (C0 + 0) [P, Q])) x,
    doc := "of an element of an algebra over a commutative ring: a root of a monic polynomial over the ring (Mathlib `IsIntegral R x`)" },
  { phrase := phrase!"separable over $v$", prenominal := false, ty := P,
    pred := close <| lamT SQ (fun _ => tt) fun _ => lamT P (fun _ => tt) fun x => app (lift (.constAt (C0 + 1) [P, Q])) x,
    doc := "of an element of an algebra over a field: its minimal polynomial is separable (Mathlib `IsSeparable K x`)" },
  elemAdj phrase!"group-like" (kk1 (C0 + 4)) "of an element of a coalgebra: its counit is `1` and its comultiplication is `a ⊗ a` (Mathlib `IsGroupLikeElem R a`)",
  { phrase := phrase!"of finite additive order", prenominal := false, ty := P, pred := close (lamT P (fun _ => tt) (k1 (C0 + 15))),
    doc := "of an element of an additive monoid: some positive multiple of it is `0` (Mathlib `IsOfFinAddOrder`)" },
  { phrase := phrase!"of finite multiplicity in $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun b => lamT P (fun _ => tt) fun a => k2 (C0 + 17) a b,
    doc := "of two elements of a monoid: some power of the first does not divide the second (Mathlib `FiniteMultiplicity a b`)" }
]
-- «SegD1: notions»
def notions : List Notion := [
  { name := phrase!"separable degree of $v$ over $v$", ty := SP ⟶ SQ ⟶ .real,
    value := close <| lamT SP (fun _ => tt) fun _ => lamT SQ (fun _ => tt) fun _ => lift (.constAt (C0 + 2) [P, Q]),
    doc := "of an extension of fields: the number of its embeddings into an algebraic closure over the base, `0` where that is infinite (Mathlib `Field.finSepDegree K L`)" },
  { name := phrase!"inseparable degree of $v$ over $v$", ty := SP ⟶ SQ ⟶ .real,
    value := close <| lamT SP (fun _ => tt) fun _ => lamT SQ (fun _ => tt) fun _ => lift (.constAt (C0 + 3) [P, Q]),
    doc := "of an extension of fields: its degree over the separable closure of the base in it, `0` where that is infinite (Mathlib `Field.finInsepDegree K L`)" },
  { name := phrase!"rank of $v$", ty := SP ⟶ .real, value := .constAt 63 [P, Q],
    doc := "of a set of vectors of a module or a vector space: the dimension of its span, `0` where that is infinite (Mathlib `Set.finrank K s`)" },
  { name := phrase!"polar form of $v$ at $v$ and $v$", ty := PQ ⟶ P ⟶ P ⟶ Q, value := .constAt (C0 + 5) [P, Q],
    doc := "of a map between additive abelian groups, such as a quadratic form: `f(x + y) - f(x) - f(y)` (Mathlib `QuadraticMap.polar`)" },
  { name := phrase!"permanent of $v$", ty := MAT ⟶ P, value := .constAt (C0 + 6) [P, Q],
    doc := "of a square matrix over a commutative ring: the sum over all permutations of the products of the entries, without signs (Mathlib `Matrix.permanent`)" },
  { name := phrase!"wronskian of $v$ and $v$", ty := POL ⟶ POL ⟶ POL, value := .constAt (C0 + 7) [P],
    doc := "of two polynomials over a commutative ring: `f g' - f' g` (Mathlib `Polynomial.wronskian`)" },
  { name := phrase!"scaling of the roots of $v$ by $v$", ty := POL ⟶ P ⟶ POL, value := .constAt (C0 + 8) [P],
    doc := "of a polynomial and an element `s` of its ring: the polynomial of the same degree whose `i`-th coefficient is multiplied by `s^(n - i)` (Mathlib `Polynomial.scaleRoots`)" },
  { name := phrase!"integral normalization of $v$", ty := POL ⟶ POL, value := .constAt (C0 + 9) [P],
    doc := "of a polynomial: the monic polynomial of the same degree whose roots are those of the polynomial times its leading coefficient (Mathlib `Polynomial.integralNormalization`)" },
  { name := phrase!"nilpotency class of $v$", ty := SP ⟶ .real, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 10),
    doc := "of a group: the length of its upper central series, `0` where it is not nilpotent (Mathlib `Group.nilpotencyClass`)" },
  { name := phrase!"nilpotency class of $v$", ty := SP ⟶ .real, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 11),
    doc := "of an additive group (Mathlib `AddGroup.nilpotencyClass`)" },
  { name := phrase!"exponent of $v$", ty := SP ⟶ .real, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 12),
    doc := "of a group or a monoid: the least `n > 0` with `gⁿ = 1` for all `g`, `0` where there is none (Mathlib `Monoid.exponent`)" },
  { name := phrase!"additive exponent of $v$", ty := SP ⟶ .real, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 13),
    doc := "of an additive group or monoid: the least `n > 0` with `n • g = 0` for all `g`, `0` where there is none (Mathlib `AddMonoid.exponent`)" },
  { name := phrase!"additive order of $v$", ty := P ⟶ .real, value := .constAt (C0 + 14) [P],
    doc := "of an element of an additive group or monoid: the least `n > 0` with `n • g = 0`, `0` where there is none (Mathlib `addOrderOf`)" },
  { name := phrase!"multiplicity of $v$ in $v$", ty := P ⟶ P ⟶ .real, value := .constAt (C0 + 16) [P],
    doc := "of two elements of a monoid: the largest `n` with `aⁿ ∣ b`, `1` where there is none (Mathlib `multiplicity a b`)" },
  { name := phrase!"set of commutators of $v$", ty := SP ⟶ SP, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 18),
    doc := "of a group: the elements `g h g⁻¹ h⁻¹` (Mathlib `commutatorSet G`)" },
  { name := phrase!"set of additive commutators of $v$", ty := SP ⟶ SP, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 19),
    doc := "of an additive group: the elements `g + h - g - h` (Mathlib `addCommutatorSet G`)" },
  { name := phrase!"set of nonunits of $v$", ty := SP ⟶ SP, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 20),
    doc := "of a monoid or a ring, also `non-units`: its elements without an inverse (Mathlib `nonunits`)" },
  { name := phrase!"set of fixed points of $v$", ty := SP ⟶ SP, value := close <| lamT SP (fun _ => tt) fun _ => kk (C0 + 22),
    doc := "of a set with an action of a group: the points that every element of the group fixes (Mathlib `MulAction.fixedPoints G X`)" }
]
-- «SegD1: notations»
def methods : List Method := []
end SegD1
#guard SegD1.K0 == SegC1.K0 + SegC1.classes.length
#guard SegD1.C0 == SegC1.C0 + SegC1.table.length

/-! ### The segments of the second round (closed) -/

namespace SegA2
/-- The number of the first class of the segment, and of its first constant. -/
def K0 : Nat := 444
def C0 : Nat := 394
-- «SegA2: classes»
def classes : List TyCon := [
  { name := w!"one-element set", lean := w!"Unique", gives := [20, 21] },                                 -- K0 + 0
  { name := w!"encodable", lean := w!"Encodable", gives := [113] },                                       -- K0 + 1
  { name := w!"denumerable", lean := w!"Denumerable", gives := [K0 + 1] },                                -- K0 + 2
  { name := w!"additive commutative monoid with one", lean := w!"AddCommMonoidWithOne", gives := [223, 169], carried := [.add] }, -- K0 + 3
  { name := w!"additive commutative group with one", lean := w!"AddCommGroupWithOne", gives := [24, 224, K0 + 3], carried := [.add] }, -- K0 + 4
  { name := w!"circular preorder", lean := w!"CircularPreorder" },                                        -- K0 + 5
  { name := w!"circular partial order", lean := w!"CircularPartialOrder", gives := [K0 + 5] },            -- K0 + 6
  { name := w!"circular order", lean := w!"CircularOrder", gives := [K0 + 6] },                           -- K0 + 7
  { name := w!"Jordan-Hölder lattice", lean := w!"JordanHolderLattice", needs := [81] },                  -- K0 + 8
  { name := w!"finite-dimensional order", lean := w!"FiniteDimensionalOrder", needs := [32], prop := true }, -- K0 + 9
  { name := w!"infinite-dimensional order", lean := w!"InfiniteDimensionalOrder", needs := [32], prop := true }] -- K0 + 10
-- «SegA2: constants» `(type, TeX name, Lean name, the classes it needs)`
def table : List (Ty × Codes × Codes × List Ty) := [
  (.real ⟶ .prop, w!"\\operatorname{KrullDimLE}", w!"Leanify.Types.KrullDimLEOf", [cls 32]),  -- C0 + 0
  (P ⟶ .prop, w!"\\operatorname{CompactElement}", w!"Leanify.Types.IsCompactElementOf", [cls 33]),  -- C0 + 1
  (P ⟶ P, w!"\\partial", w!"Leanify.Types.coheytingBoundaryOf", [cls 221]),  -- C0 + 2
  (P ⟶ P ⟶ P, w!"(#1\\Rightarrow #2)", w!"Leanify.Types.himpOf", [cls 129]),  -- C0 + 3
  (P ⟶ P ⟶ P, w!"(#1\\Leftrightarrow #2)", w!"Leanify.Types.bihimpOf", [cls 129]),  -- C0 + 4
  (P ⟶ P, w!"\\operatorname{hnot}", w!"Leanify.Types.hnotOf", [cls 221]),  -- C0 + 5
  (P ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{btw}", w!"Leanify.Types.btwOf", [cls (K0 + 5)]),  -- C0 + 6
  (P ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{sbtw}", w!"Leanify.Types.sbtwOf", [cls (K0 + 5)]),  -- C0 + 7
  (P ⟶ P ⟶ SP, w!"\\operatorname{cIcc}", w!"Leanify.Types.cIccOf", [cls (K0 + 5)]),  -- C0 + 8
  (P ⟶ P ⟶ SP, w!"\\operatorname{cIoo}", w!"Leanify.Types.cIooOf", [cls (K0 + 5)]),  -- C0 + 9
  (SP ⟶ .prop, w!"\\operatorname{Club}", w!"Leanify.Types.IsClubOf", [cls 34]),  -- C0 + 10
  (SP ⟶ .prop, w!"\\operatorname{Stationary}", w!"Leanify.Types.IsStationaryOf", [cls 34]),  -- C0 + 11
  (SP ⟶ .prop, w!"\\operatorname{DirSupClosed}", w!"Leanify.Types.DirSupClosedOf", [cls 32]),  -- C0 + 12
  (SP ⟶ .prop, w!"\\operatorname{DirSupInacc}", w!"Leanify.Types.DirSupInaccOf", [cls 32]),  -- C0 + 13
  (SP ⟶ .prop, w!"\\operatorname{CountableSupClosed}", w!"Leanify.Types.CountableSupClosedOf", [cls 30]),  -- C0 + 14
  (SP ⟶ .prop, w!"\\operatorname{CountableInfClosed}", w!"Leanify.Types.CountableInfClosedOf", [cls 30]),  -- C0 + 15
  (SP ⟶ .prop, w!"\\operatorname{SupIndep}", w!"Leanify.Types.sSupIndepOf", [cls 83]),  -- C0 + 16
  (SP ⟶ .prop, w!"\\operatorname{Intersecting}", w!"Leanify.Types.IntersectingOf", [cls 81, cls 193]),  -- C0 + 17
  (SP ⟶ .prop, w!"\\operatorname{StrongAntichain}", w!"Leanify.Types.IsStrongAntichainLE", [cls 30]),  -- C0 + 18
  (SP ⟶ .prop, w!"\\operatorname{ThreeGPFree}", w!"Leanify.Types.ThreeGPFreeOf", [cls 3]),  -- C0 + 19
  (SP ⟶ .prop, w!"\\operatorname{AddDissociated}", w!"Leanify.Types.AddDissociatedOf", [cls 24]),  -- C0 + 20
  (SP ⟶ .prop, w!"\\operatorname{MulDissociated}", w!"Leanify.Types.MulDissociatedOf", [cls 5]),  -- C0 + 21
  (SP ⟶ SP ⟶ .prop, w!"\\operatorname{CofinalFor}", w!"Leanify.Types.IsCofinalForOf", [cls 30]),  -- C0 + 22
  (SP ⟶ SP ⟶ .prop, w!"\\operatorname{CoinitialFor}", w!"Leanify.Types.IsCoinitialForOf", [cls 30]),  -- C0 + 23
  (SP ⟶ SP ⟶ .prop, w!"\\operatorname{RelLowerSet}", w!"Leanify.Types.IsRelLowerSetOf", [cls 30]),  -- C0 + 24
  (SP ⟶ SP ⟶ .prop, w!"\\operatorname{RelUpperSet}", w!"Leanify.Types.IsRelUpperSetOf", [cls 30]),  -- C0 + 25
  (SP ⟶ P ⟶ SP, w!"\\operatorname{ordConnectedComponent}", w!"Leanify.Types.ordConnectedComponentOf", [cls 34]),  -- C0 + 26
  (PQ ⟶ .prop, w!"\\operatorname{NormalFunction}", w!"Leanify.Types.IsNormalOf", [cls 34, cls 34 Q]),  -- C0 + 27
  (PQ ⟶ .prop, w!"\\operatorname{\\omega ScottContinuous}", w!"Leanify.Types.omegaScottContinuousOf", [cls 222, cls 222 Q]),  -- C0 + 28
  ((Q ⟶ P) ⟶ PQ ⟶ .prop, w!"\\operatorname{OrderRightAdjoint}", w!"Leanify.Types.IsOrderRightAdjointOf", [cls 32, cls 32 Q]),  -- C0 + 29
  (SP ⟶ PQ ⟶ .prop, w!"\\operatorname{EquitableOn}", w!"Leanify.Types.EquitableOnOf", [cls 30 Q, cls 6 Q, cls 1 Q]),  -- C0 + 30
  ((P ⟶ .real) ⟶ .prop, w!"\\operatorname{PowMul}", w!"Leanify.Types.IsPowMulOf", [cls 3]),  -- C0 + 31
  (RP ⟶ RP, w!"\\operatorname{ReflTransGen}", w!"Relation.ReflTransGen", []),  -- C0 + 32
  (RP ⟶ RP, w!"\\operatorname{ReflGen}", w!"Relation.ReflGen", []),  -- C0 + 33
  (RP ⟶ RP, w!"\\operatorname{EqvGen}", w!"Relation.EqvGen", []),  -- C0 + 34
  (RP ⟶ RP, w!"\\operatorname{SymmGen}", w!"Relation.SymmGen", []),  -- C0 + 35
  (RP ⟶ RP, w!"\\operatorname{AntisymmRel}", w!"AntisymmRel", []),  -- C0 + 36
  (RP ⟶ RP, w!"\\operatorname{IncompRel}", w!"IncompRel", []),  -- C0 + 37
  (RP ⟶ .prop, w!"\\operatorname{WellQuasiOrdered}", w!"WellQuasiOrdered", []),  -- C0 + 38
  (RP ⟶ .prop, w!"\\operatorname{StrictTotalOrder}", w!"Leanify.Types.IsStrictTotalOrderRel", []),  -- C0 + 39
  (RP ⟶ .prop, w!"\\operatorname{StrictWeakOrder}", w!"Leanify.Types.IsStrictWeakOrderRel", []),  -- C0 + 40
  (RP ⟶ .prop, w!"\\operatorname{OrderConnected}", w!"Leanify.Types.IsOrderConnectedRel", []),  -- C0 + 41
  (RP ⟶ .prop, w!"\\operatorname{Directed}", w!"Leanify.Types.IsDirectedRel", [])]  -- C0 + 42
-- «SegA2: nouns of types»
def kinds : List Noun := [
  kind phrase!"one-element set" phrase!"one-element sets" [K0 + 0] "a set with exactly one element, which is named (Mathlib `Unique`)",
  kind phrase!"one-point set" phrase!"one-point sets" [K0 + 0] "(Mathlib `Unique`)",
  kind phrase!"encodable set" phrase!"encodable sets" [K0 + 1] "a set with an injection into the natural numbers that has a computable partial inverse (Mathlib `Encodable`)",
  kind phrase!"denumerable set" phrase!"denumerable sets" [K0 + 2] "a set with a bijection to the natural numbers (Mathlib `Denumerable`)",
  kind phrase!"additive commutative monoid with one" phrase!"additive commutative monoids with one" [K0 + 3] "(Mathlib `AddCommMonoidWithOne`)",
  kind phrase!"additive commutative group with one" phrase!"additive commutative groups with one" [K0 + 4] "(Mathlib `AddCommGroupWithOne`)",
  kind phrase!"circular preorder" phrase!"circular preorders" [K0 + 5] "a set with a betweenness relation of three elements that is reflexive and cyclic, and a strict one (Mathlib `CircularPreorder`)",
  kind phrase!"circular partial order" phrase!"circular partial orders" [K0 + 6] "a circular preorder whose betweenness is antisymmetric (Mathlib `CircularPartialOrder`)",
  kind phrase!"circular order" phrase!"circular orders" [K0 + 7] "a circular partial order in which of three elements the second is between the others one way or the other (Mathlib `CircularOrder`)",
  kind phrase!"circularly ordered set" phrase!"circularly ordered sets" [K0 + 7] "(Mathlib `CircularOrder`)",
  kind phrase!"jordan-hölder lattice" phrase!"jordan-hölder lattices" [81, K0 + 8] "a lattice with a relation of maximality and one of isomorphism of pairs for which the Jordan-Hölder theorem holds (Mathlib `JordanHolderLattice`)",
  kind phrase!"jordan-holder lattice" phrase!"jordan-holder lattices" [81, K0 + 8] "(Mathlib `JordanHolderLattice`)",
  kind phrase!"finite-dimensional order" phrase!"finite-dimensional orders" [32, K0 + 9] "a preordered set whose strictly increasing chains have bounded length (Mathlib `FiniteDimensionalOrder`)",
  kind phrase!"infinite-dimensional order" phrase!"infinite-dimensional orders" [32, K0 + 10] "a preordered set with strictly increasing chains of every length (Mathlib `InfiniteDimensionalOrder`)"]
-- «SegA2: modifiers of nouns of types»
def kindMods : List Modifier := [
  -- (`of Krull dimension at most $v$` is said of a commutative ring, in segment D: of two
  -- modifiers with the same words, the first in the list is read, whatever the noun; the
  -- length of a chain is its number of steps, so this is the Krull dimension of the order)
  kindNum phrase!"with chains of length at most $v$" (.app (.constAt (C0 + 0) [P]) (.loc 1))
    "of a preordered set: every strictly increasing chain has at most `n + 1` elements (Mathlib `Order.KrullDimLE n α`)"]
-- «SegA2: nouns»
def nouns : List Noun := [
  elemNoun phrase!"compact element" phrase!"compact elements" (k1 (C0 + 1)) "of a complete lattice: below the supremum of a set, it is below the supremum of a finite part of it (Mathlib `IsCompactElement`)",
  subsetNoun phrase!"club set" phrase!"club sets" (k1 (C0 + 10)) "of a totally ordered set: closed under suprema and unbounded (Mathlib `IsClub`)",
  subsetNoun phrase!"closed unbounded set" phrase!"closed unbounded sets" (k1 (C0 + 10)) "(Mathlib `IsClub`)",
  subsetNoun phrase!"stationary set" phrase!"stationary sets" (k1 (C0 + 11)) "of a totally ordered set: it meets every club set (Mathlib `IsStationary`)",
  subsetNoun phrase!"intersecting family" phrase!"intersecting families" (k1 (C0 + 17)) "of elements of a lattice with a least element: no two of them are disjoint (Mathlib `Set.Intersecting`)",
  subsetNoun phrase!"strong antichain" phrase!"strong antichains" (k1 (C0 + 18)) "of an ordered set: no two distinct elements have a common upper bound (Mathlib `IsStrongAntichain (· ≤ ·)`)",
  relNoun phrase!"relative lower set" phrase!"relative lower sets" (fun a h => k2 (C0 + 24) h a) "of a subset of an ordered set: a part of it that has, with each element, every smaller element of the subset (Mathlib `IsRelLowerSet`)",
  relNoun phrase!"relative upper set" phrase!"relative upper sets" (fun a h => k2 (C0 + 25) h a) "of a subset of an ordered set: a part of it that has, with each element, every larger element of the subset (Mathlib `IsRelUpperSet`)",
  mapNoun phrase!"normal function" phrase!"normal functions" (kk1 (C0 + 27)) "between totally ordered sets: strictly increasing, and its value at a successor limit is the least upper bound of the values below (Mathlib `Order.IsNormal`)",
  { sing := phrase!"order right adjoint", plural := phrase!"order right adjoints", ty := PQ, pred := mapP (fun _ => tt), needsArg := true,
    arg := some ([w!"of"], Q ⟶ P, close <| lamT (Q ⟶ P) (fun _ => tt) fun f => lamT PQ (fun _ => tt) fun g => kk2 (C0 + 29) f g),
    doc := "of a map between ordered sets, said of a map the other way: `g y` is the least upper bound of the `x` with `f x ≤ y` (Mathlib `IsOrderRightAdjoint f g`)" },
  relationNoun phrase!"well-quasi-order" phrase!"well-quasi-orders" (k1 (C0 + 38)) "a relation for which every sequence has two terms, the earlier related to the later (Mathlib `WellQuasiOrdered`)",
  relationNoun phrase!"strict total order" phrase!"strict total orders" (k1 (C0 + 39)) "a relation that is irreflexive, transitive and trichotomous (Mathlib `IsStrictTotalOrder`)",
  relationNoun phrase!"strict weak order" phrase!"strict weak orders" (k1 (C0 + 40)) "a strict partial order whose incomparability is transitive (Mathlib `IsStrictWeakOrder`)"]
-- «SegA2: modifiers»
def mods : List Modifier := [
  { phrase := phrase!"between $v$ and $v$ in the circular order", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun a => lamT P (fun _ => tt) fun c => lamT P (fun _ => tt) fun b => app (k2 (C0 + 6) a b) c,
    doc := "of three elements of a circular order: going round from the first, the element comes before the last (Mathlib `btw a b c`)" },
  { phrase := phrase!"strictly between $v$ and $v$ in the circular order", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun a => lamT P (fun _ => tt) fun c => lamT P (fun _ => tt) fun b => app (k2 (C0 + 7) a b) c,
    doc := "(Mathlib `sbtw a b c`)" },
  { phrase := phrase!"stable under directed suprema", prenominal := false, ty := SP, pred := setP (k1 (C0 + 12)),
    doc := "of a subset of an ordered set: it has the least upper bound of each of its nonempty directed parts that has one (Mathlib `DirSupClosed`)" },
  { phrase := phrase!"inaccessible by directed suprema", prenominal := false, ty := SP, pred := setP (k1 (C0 + 13)),
    doc := "of a subset of an ordered set: a nonempty directed set whose least upper bound is in it meets it (Mathlib `DirSupInacc`)" },
  { phrase := phrase!"stable under countable suprema", prenominal := false, ty := SP, pred := setP (k1 (C0 + 14)),
    doc := "of a subset of an ordered set: it has every least upper bound of a nonempty countable part of it (Mathlib `CountableSupClosed`)" },
  { phrase := phrase!"stable under countable infima", prenominal := false, ty := SP, pred := setP (k1 (C0 + 15)),
    doc := "of a subset of an ordered set: it has every greatest lower bound of a nonempty countable part of it (Mathlib `CountableInfClosed`)" },
  { phrase := phrase!"free of three-term geometric progressions", prenominal := false, ty := SP, pred := setP (k1 (C0 + 19)),
    doc := "of a subset of a monoid: `a c = b b` for three of its elements only where `a = b` (Mathlib `ThreeGPFree`)" },
  preS phrase!"directed-sup-closed" (k1 (C0 + 12)) "of a subset of an ordered set (Mathlib `DirSupClosed`)",
  preS phrase!"countably sup-closed" (k1 (C0 + 14)) "of a subset of an ordered set (Mathlib `CountableSupClosed`)",
  preS phrase!"countably inf-closed" (k1 (C0 + 15)) "of a subset of an ordered set (Mathlib `CountableInfClosed`)",
  preS phrase!"progression-free" (k1 (C0 + 19)) "of a subset of a monoid: without three-term geometric progressions (Mathlib `ThreeGPFree`)",
  preS phrase!"sup-independent" (k1 (C0 + 16)) "of a subset of a complete lattice: each element is disjoint from the supremum of the others (Mathlib `sSupIndep`)",
  preS phrase!"supremum-independent" (k1 (C0 + 16)) "(Mathlib `sSupIndep`)",
  preS phrase!"dissociated" (k1 (C0 + 20)) "of a subset of an additive abelian group: distinct finite parts of it have distinct sums (Mathlib `AddDissociated`)",
  preS phrase!"dissociated" (k1 (C0 + 21)) "of a subset of an abelian group: distinct finite parts of it have distinct products (Mathlib `MulDissociated`)",
  { phrase := phrase!"cofinal for $v$", prenominal := false, ty := SP,
    pred := close <| lamT SP (fun _ => tt) fun t => lamT SP (fun _ => tt) fun s => k2 (C0 + 22) s t,
    doc := "of two subsets of an ordered set: every element of the first is below an element of the second (Mathlib `IsCofinalFor s t`)" },
  { phrase := phrase!"coinitial for $v$", prenominal := false, ty := SP,
    pred := close <| lamT SP (fun _ => tt) fun t => lamT SP (fun _ => tt) fun s => k2 (C0 + 23) s t,
    doc := "of two subsets of an ordered set: every element of the first is above an element of the second (Mathlib `IsCoinitialFor s t`)" },
  mapAdj phrase!"omega-scott continuous" (kk1 (C0 + 28)) "of a map between omega-complete partial orders: it keeps the suprema of increasing sequences (Mathlib `OmegaCompletePartialOrder.ωScottContinuous`)",
  mapAdj phrase!"omega-scott-continuous" (kk1 (C0 + 28)) "(Mathlib `OmegaCompletePartialOrder.ωScottContinuous`)",
  { phrase := phrase!"equitable on $v$", prenominal := false, ty := PQ,
    pred := close <| lamT SP (fun _ => tt) fun a => lamT PQ (fun _ => tt) fun f => kk2 (C0 + 30) a f,
    doc := "of a map to an ordered set with `+` and `1`, and a set of its domain: any two of its values on the set differ by at most `1` (Mathlib `Set.EquitableOn`)" },
  { phrase := phrase!"power-multiplicative", prenominal := true, ty := P ⟶ .real,
    pred := close <| lamT (P ⟶ .real) (fun _ => tt) fun f => k1 (C0 + 31) f,
    doc := "of a real function on a monoid: `f (a ^ n) = f a ^ n` for `n ≥ 1` (Mathlib `IsPowMul`)" },
  relationAdj phrase!"order-connected" (k1 (C0 + 41)) "of a relation: `a < c` gives `a < b` or `b < c` (Mathlib `IsOrderConnected`)",
  relationAdj phrase!"directed" (k1 (C0 + 42)) "of a relation: every two elements are related to a common one (Mathlib `IsDirected`)"]
-- «SegA2: notions»
def notions : List Notion := [
  { name := phrase!"co-heyting boundary of $v$", ty := P ⟶ P, value := .constAt (C0 + 2) [P],
    doc := "of an element of a co-Heyting algebra: its meet with its co-Heyting negation (Mathlib `Coheyting.boundary`)" },
  { name := phrase!"heyting implication of $v$ and $v$", ty := P ⟶ P ⟶ P, value := .constAt (C0 + 3) [P],
    doc := "of two elements of a Heyting algebra: the greatest `c` with `c ⊓ a ≤ b` (Mathlib `a ⇨ b`)" },
  { name := phrase!"bi-implication of $v$ and $v$", ty := P ⟶ P ⟶ P, value := .constAt (C0 + 4) [P],
    doc := "of two elements of a Heyting algebra: `(b ⇨ a) ⊓ (a ⇨ b)` (Mathlib `bihimp`)" },
  { name := phrase!"co-heyting negation of $v$", ty := P ⟶ P, value := .constAt (C0 + 5) [P],
    doc := "of an element of a co-Heyting algebra: the least `b` with `a ⊔ b = ⊤` (Mathlib `￢a`)" },
  { name := phrase!"closed circular interval from $v$ to $v$", ty := P ⟶ P ⟶ SP, value := .constAt (C0 + 8) [P],
    doc := "in a circular order: the elements between the two (Mathlib `Set.cIcc`)" },
  { name := phrase!"open circular interval from $v$ to $v$", ty := P ⟶ P ⟶ SP, value := .constAt (C0 + 9) [P],
    doc := "in a circular order: the elements strictly between the two (Mathlib `Set.cIoo`)" },
  { name := phrase!"order-connected component of $v$ in $v$", ty := P ⟶ SP ⟶ SP,
    value := close <| lamT P (fun _ => tt) fun x => lamT SP (fun _ => tt) fun s => k2 (C0 + 26) s x,
    doc := "of a point and a subset of a totally ordered set: the points `y` with the whole interval between `x` and `y` in the subset (Mathlib `Set.ordConnectedComponent`)" },
  { name := phrase!"reflexive transitive closure of $v$", ty := RP ⟶ RP, value := .constAt (C0 + 32) [P],
    doc := "of a relation: the least reflexive and transitive relation above it (Mathlib `Relation.ReflTransGen`)" },
  { name := phrase!"reflexive closure of $v$", ty := RP ⟶ RP, value := .constAt (C0 + 33) [P],
    doc := "of a relation (Mathlib `Relation.ReflGen`)" },
  { name := phrase!"equivalence relation generated by $v$", ty := RP ⟶ RP, value := .constAt (C0 + 34) [P],
    doc := "by a relation: the least equivalence relation above it (Mathlib `Relation.EqvGen`)" },
  { name := phrase!"symmetric closure of $v$", ty := RP ⟶ RP, value := .constAt (C0 + 35) [P],
    doc := "of a relation: `r a b ∨ r b a` (Mathlib `Relation.SymmGen`)" },
  { name := phrase!"symmetric part of $v$", ty := RP ⟶ RP, value := .constAt (C0 + 36) [P],
    doc := "of a relation: `r a b ∧ r b a`, the equivalence of a preorder (Mathlib `AntisymmRel`)" },
  { name := phrase!"incomparability relation of $v$", ty := RP ⟶ RP, value := .constAt (C0 + 37) [P],
    doc := "of a relation: `¬ r a b ∧ ¬ r b a` (Mathlib `IncompRel`)" }]
-- «SegA2: notations»
def methods : List Method := []
end SegA2

-- (the numbers of the second round follow those of the first)
#guard SegA2.K0 == SegD1.K0 + SegD1.classes.length
#guard SegA2.C0 == SegD1.C0 + SegD1.table.length

namespace SegB2
/-- The number of the first class of the segment, and of its first constant. -/
def K0 : Nat := 455
def C0 : Nat := 437
-- «SegB2: classes»
def classes : List TyCon := [
  { name := w!"involutive negation", lean := w!"InvolutiveNeg", gives := [8] },                              -- K0 + 0
  { name := w!"involutive inversion", lean := w!"InvolutiveInv", gives := [2] },                             -- K0 + 1
  { name := w!"distributive negation", lean := w!"HasDistribNeg", needs := [0], gives := [K0 + 0] },         -- K0 + 2
  { name := w!"normalization monoid", lean := w!"NormalizationMonoid", needs := [185] },                     -- K0 + 3
  { name := w!"normalized GCD monoid", lean := w!"NormalizedGCDMonoid", needs := [152], gives := [153] },    -- K0 + 4
  { name := w!"strong normalization monoid", lean := w!"StrongNormalizationMonoid", needs := [152] },        -- K0 + 5
  { name := w!"strongly normalized GCD monoid", lean := w!"StrongNormalizedGCDMonoid", needs := [152], gives := [K0 + 5, 153] }, -- K0 + 6
  { name := w!"left cancellative monoid", lean := w!"LeftCancelMonoid", gives := [3, SegB1.K0 + 4], carried := [.mul] },   -- K0 + 7
  { name := w!"right cancellative monoid", lean := w!"RightCancelMonoid", gives := [3, SegB1.K0 + 5], carried := [.mul] }, -- K0 + 8
  { name := w!"cancellative commutative monoid", lean := w!"CancelCommMonoid", gives := [80, K0 + 7], carried := [.mul] }, -- K0 + 9
  { name := w!"right cancellative additive monoid", lean := w!"AddRightCancelMonoid", gives := [167, SegB1.K0 + 7], carried := [.add] }, -- K0 + 10
  { name := w!"cancellative additive monoid", lean := w!"AddCancelMonoid", gives := [SegB1.K0 + 8, K0 + 10], carried := [.add] }, -- K0 + 11
  { name := w!"Dedekind-finite", lean := w!"IsDedekindFiniteMonoid", needs := [3], prop := true },           -- K0 + 12
  { name := w!"Dedekind-finite addition", lean := w!"IsDedekindFiniteAddMonoid", needs := [167], prop := true }, -- K0 + 13
  { name := w!"multiplicatively archimedean", lean := w!"MulArchimedean", needs := [80, 33], prop := true },  -- K0 + 14
  { name := w!"formally real", lean := w!"IsFormallyReal", needs := [169, 0], prop := true },                -- K0 + 15
  -- (classes of a type over another type of the article)
  { name := w!"nilpotent", lean := w!"LieModule.IsNilpotent", args := [.par 1], needs := [SegB1.K0 + 55], argNeeds := [96], prop := true }, -- K0 + 16
  { name := w!"trivial", lean := w!"LieModule.IsTrivial", args := [.par 1], needs := [SegB1.K0 + 55], argNeeds := [96], prop := true }, -- K0 + 17
  { name := w!"transitive", lean := w!"AddAction.IsPretransitive", args := [.par 1], needs := [SegB1.K0 + 54], argNeeds := [167], prop := true }, -- K0 + 18
  { name := w!"faithful", lean := w!"FaithfulVAdd", args := [.par 1], needs := [SegB1.K0 + 54], argNeeds := [167], prop := true } -- K0 + 19
  ]
-- «SegB2: constants» `(type, TeX name, Lean name, the classes it needs)`
def table : List (Ty × Codes × Codes × List Ty) := [
  (P ⟶ P ⟶ .prop, w!"\\operatorname{Conj}", w!"Leanify.Types.IsConjOf", [cls 3]),                            -- C0 + 0
  (P ⟶ P ⟶ .prop, w!"\\operatorname{AddConj}", w!"Leanify.Types.IsAddConjOf", [cls 167]),                    -- C0 + 1
  (P ⟶ SP, w!"\\operatorname{conj}", w!"Leanify.Types.conjugatesOfElt", [cls 3]),                            -- C0 + 2
  (P ⟶ SP, w!"\\operatorname{conj}^{+}", w!"Leanify.Types.addConjugatesOfElt", [cls 167]),                   -- C0 + 3
  (SP ⟶ SP, w!"\\operatorname{conj}", w!"Leanify.Types.conjugatesOfSetOf", [cls 4]),                         -- C0 + 4
  (SP ⟶ SP, w!"\\operatorname{conj}^{+}", w!"Leanify.Types.addConjugatesOfSetOf", [cls 168]),                -- C0 + 5
  (P ⟶ .prop, w!"\\operatorname{SelfInv}", w!"Leanify.Types.IsSelfInvOf", [cls 2]),                          -- C0 + 6
  (P ⟶ .prop, w!"\\operatorname{SelfNeg}", w!"Leanify.Types.IsSelfNegOf", [cls 8]),                          -- C0 + 7
  (P ⟶ .prop, w!"\\operatorname{StarProjection}", w!"Leanify.Types.IsStarProjectionOf", [cls 0, cls (SegB1.K0 + 49)]), -- C0 + 8
  (P ⟶ .prop, w!"\\operatorname{AddIrreducible}", w!"Leanify.Types.IsAddIrreducibleOf", [cls 167]),          -- C0 + 9
  (P ⟶ P ⟶ .prop, w!"\\operatorname{DvdNotUnit}", w!"Leanify.Types.DvdNotUnitOf", [cls 152]),                -- C0 + 10
  (PQ ⟶ .prop, w!"\\operatorname{Odd}", w!"Leanify.Types.IsOddMap", [cls 8, cls 8 Q]),                       -- C0 + 11
  (PQ ⟶ .prop, w!"\\operatorname{Even}", w!"Leanify.Types.IsEvenMap", [cls 8]),                              -- C0 + 12
  (PQ ⟶ P ⟶ .prop, w!"\\operatorname{Antiperiodic}", w!"Leanify.Types.IsAntiperiodicMap", [cls 6, cls 8 Q]), -- C0 + 13
  (PQ ⟶ SP, w!"\\operatorname{mulSupp}", w!"Leanify.Types.mulSupportOf", [cls 1 Q]),                         -- C0 + 14
  (PQ ⟶ .prop, w!"\\operatorname{FiniteSupport}", w!"Leanify.Types.HasFiniteSupportMap", [cls 7 Q]),         -- C0 + 15
  (PQ ⟶ .prop, w!"\\operatorname{FiniteMulSupport}", w!"Leanify.Types.HasFiniteMulSupportMap", [cls 1 Q]),   -- C0 + 16
  (PQ ⟶ .prop, w!"\\operatorname{Nonarchimedean}", w!"Leanify.Types.IsNonarchimedeanMap", [cls 6, cls 34 Q]), -- C0 + 17
  (PQ ⟶ .prop, w!"\\operatorname{AbsoluteValue}", w!"Leanify.Types.IsAbsoluteValueMap", [cls 142, cls 142 Q, cls 33 Q]), -- C0 + 18
  (SP ⟶ .prop, w!"\\operatorname{Solid}", w!"Leanify.Types.IsSolidSet", [cls 81, cls 24]),                   -- C0 + 19
  (SP ⟶ SP, w!"\\operatorname{solid}", w!"Leanify.Types.solidClosureOf", [cls 81, cls 24]),                  -- C0 + 20
  (P ⟶ P, w!"#^{+}", w!"Leanify.Types.posPartOf", [cls 81, cls 168]),                                        -- C0 + 21
  (P ⟶ P, w!"#^{-}", w!"Leanify.Types.negPartOf", [cls 81, cls 168]),                                        -- C0 + 22
  (P ⟶ .real, w!"\\operatorname{round}", w!"Leanify.Types.roundOf", [cls 10, cls 34, cls 225]),              -- C0 + 23
  (P ⟶ .real, w!"\\lfloor #\\rfloor", w!"Leanify.Types.natFloorOf", [cls 142, cls 33, cls 226]),            -- C0 + 24
  (P ⟶ .real, w!"\\lceil #\\rceil", w!"Leanify.Types.natCeilOf", [cls 142, cls 33, cls 226]),               -- C0 + 25
  (P ⟶ P ⟶ P, w!"\\gcd", w!"Leanify.Types.euclGcdOf", [cls 59]),                                            -- C0 + 26
  (P ⟶ P ⟶ P, w!"\\operatorname{lcm}", w!"Leanify.Types.euclLcmOf", [cls 59]),                              -- C0 + 27
  (P ⟶ P ⟶ P, w!"#1 / #2", w!"Leanify.Types.euclQuotOf", [cls 59]),                                          -- C0 + 28
  (P ⟶ P ⟶ P, w!"#1 \\bmod #2", w!"Leanify.Types.euclRemOf", [cls 59]),                                     -- C0 + 29
  (P ⟶ P, w!"\\operatorname{normalize}", w!"Leanify.Types.normalizeOf", [cls 185, cls (K0 + 3)]),            -- C0 + 30
  (.real ⟶ .prop, w!"\\operatorname{MixedCharZero}", w!"Leanify.Types.HasMixedCharZero", [cls 11]),          -- C0 + 31
  (P ⟶ P, w!"#^{\\ast}", w!"Leanify.Types.kstarOf", [cls (SegB1.K0 + 34)])                                   -- C0 + 32
  ]
-- «SegB2: nouns of types»
def kinds : List Noun := [
  kind phrase!"set with an involutive negation" phrase!"sets with an involutive negation" [K0 + 0] "a set with an operation `-` that is its own inverse (Mathlib `InvolutiveNeg`)",
  kind phrase!"set with an involutive inversion" phrase!"sets with an involutive inversion" [K0 + 1] "a set with an operation `⁻¹` that is its own inverse (Mathlib `InvolutiveInv`)",
  kind phrase!"normalization monoid" phrase!"normalization monoids" [185, K0 + 3] "a monoid with zero with a choice of a unit for each element, which makes one of its associates normal (Mathlib `NormalizationMonoid`)",
  kind phrase!"normalized GCD monoid" phrase!"normalized GCD monoids" [152, K0 + 4] "a GCD monoid whose greatest common divisors and least common multiples are normal (Mathlib `NormalizedGCDMonoid`)",
  kind phrase!"strong normalization monoid" phrase!"strong normalization monoids" [152, K0 + 5] "a normalization monoid whose normal elements are closed under multiplication (Mathlib `StrongNormalizationMonoid`)",
  kind phrase!"strongly normalized GCD monoid" phrase!"strongly normalized GCD monoids" [152, K0 + 6] "(Mathlib `StrongNormalizedGCDMonoid`)",
  kind phrase!"left cancellative monoid" phrase!"left cancellative monoids" [K0 + 7] "a monoid in which `a * b = a * c` gives `b = c` (Mathlib `LeftCancelMonoid`)",
  kind phrase!"right cancellative monoid" phrase!"right cancellative monoids" [K0 + 8] "a monoid in which `b * a = c * a` gives `b = c` (Mathlib `RightCancelMonoid`)",
  kind phrase!"cancellative commutative monoid" phrase!"cancellative commutative monoids" [K0 + 9] "(Mathlib `CancelCommMonoid`)",
  kind phrase!"right cancellative additive monoid" phrase!"right cancellative additive monoids" [K0 + 10] "(Mathlib `AddRightCancelMonoid`)",
  kind phrase!"cancellative additive monoid" phrase!"cancellative additive monoids" [K0 + 11] "an additive monoid in which a summand can be cancelled on either side (Mathlib `AddCancelMonoid`)",
  kind phrase!"dedekind-finite additive monoid" phrase!"dedekind-finite additive monoids" [167, K0 + 13] "an additive monoid in which `a + b = 0` gives `b + a = 0` (Mathlib `IsDedekindFiniteAddMonoid`)",
  kind phrase!"lattice-ordered additive abelian group" phrase!"lattice-ordered additive abelian groups" [24, 81, 171] "an additive abelian group that is a lattice, with addition monotone (Mathlib `AddCommGroup`, `Lattice`, `IsOrderedAddMonoid`)",
  kindOver phrase!"nilpotent lie ring module" phrase!"nilpotent lie ring modules" [cls 24, clsOver (SegB1.K0 + 55) Q, clsOver (K0 + 16) Q] "over a Lie ring `L` of the article: its lower central series reaches `0` (Mathlib `LieModule.IsNilpotent L M`)",
  kindOver phrase!"trivial lie ring module" phrase!"trivial lie ring modules" [cls 24, clsOver (SegB1.K0 + 55) Q, clsOver (K0 + 17) Q] "over a Lie ring `L` of the article: every bracket `⁅x, m⁆` is `0` (Mathlib `LieModule.IsTrivial L M`)",
  kindOver phrase!"transitive additive action set" phrase!"transitive additive action sets" [clsOver (SegB1.K0 + 54) Q, clsOver (K0 + 18) Q] "over an additive monoid `G` of the article: any point is translated to any other (Mathlib `AddAction.IsPretransitive G X`)",
  kindOver phrase!"faithful additive action set" phrase!"faithful additive action sets" [clsOver (SegB1.K0 + 54) Q, clsOver (K0 + 19) Q] "over an additive monoid `G` of the article: only `0` translates every point to itself (Mathlib `FaithfulVAdd G X`)"
  ]
-- «SegB2: modifiers of nouns of types»
def kindMods : List Modifier := [
  { phrase := phrase!"with distributive negation", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 2))),
    doc := "of a set with a multiplication: it has an involutive negation with `(-a) * b = -(a * b) = a * (-b)` (Mathlib `HasDistribNeg`)" },
  kindAdj phrase!"dedekind-finite" (K0 + 12) "of a monoid: `a * b = 1` gives `b * a = 1` (Mathlib `IsDedekindFiniteMonoid`)",
  kindAdj phrase!"multiplicatively archimedean" (K0 + 14) "of an ordered commutative monoid: every element is below a power of every element above `1` (Mathlib `MulArchimedean`)",
  kindAdj phrase!"formally real" (K0 + 15) "of a ring or a semiring: `0` is not a nonempty sum of nonzero squares (Mathlib `IsFormallyReal`)",
  kindNum phrase!"of mixed characteristic $v$" (.app (.constAt (C0 + 31) [P]) (.loc 1))
    "of a commutative ring: of characteristic zero, with an ideal whose quotient has characteristic `p` (Mathlib `MixedCharZero R p`)"
  ]
-- «SegB2: nouns»
def nouns : List Noun := [
  elemNoun phrase!"star projection" phrase!"star projections" (k1 (C0 + 8)) "of a set with a multiplication and a star: an idempotent that is self-adjoint (Mathlib `IsStarProjection`)",
  { sing := phrase!"proper divisor", plural := phrase!"proper divisors", ty := P, pred := close (lamT P (fun _ => tt) fun _ => tt), needsArg := true,
    arg := some ([w!"of"], P, close <| lamT P (fun _ => tt) fun b => lamT P (fun _ => tt) fun a => k2 (C0 + 10) a b),
    doc := "of an element of a commutative monoid with zero: a divisor other than `0` whose cofactor is no unit (Mathlib `DvdNotUnit a b`, of `a`, a proper divisor of `b`)" },
  { sing := phrase!"conjugate", plural := phrase!"conjugates", ty := P, pred := close (lamT P (fun _ => tt) fun _ => tt), needsArg := true,
    arg := some ([w!"of"], P, close <| lamT P (fun _ => tt) fun a => lamT P (fun _ => tt) fun b => k2 (C0 + 0) a b),
    doc := "of an element of a monoid: an element `b` with `c * a = b * c` for a unit `c` (Mathlib `IsConj a b`, of `b`, a conjugate of `a`)" },
  mapNoun phrase!"absolute value" phrase!"absolute values" (kk1 (C0 + 18)) "of a map from a semiring to an ordered semiring: nonnegative, `0` only at `0`, additive up to `≤` and multiplicative (Mathlib `IsAbsoluteValue`)"
  ]
-- «SegB2: modifiers»
def mods : List Modifier := [
  -- (`conjugate to $v$` of two elements of a monoid is not a modifier here: an article that
  -- defines the words itself (tests/TypeMaps) would have two meanings; the noun `conjugate` is)
  { phrase := phrase!"additively conjugate to $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun b => lamT P (fun _ => tt) fun a => k2 (C0 + 1) a b,
    doc := "of two elements of an additive monoid (Mathlib `IsAddConj`)" },
  elemAdj phrase!"self-inverse" (k1 (C0 + 6)) "of an element of a set with an inversion: `a⁻¹ = a` (Mathlib `IsSelfInv`)",
  elemAdj phrase!"additively self-inverse" (k1 (C0 + 7)) "of an element of a set with a negation: `-a = a` (Mathlib `IsSelfNeg`)",
  elemAdj phrase!"additively irreducible" (k1 (C0 + 9)) "of an element of an additive monoid: no additive unit, and one of two summands of it is always one (Mathlib `AddIrreducible`)",
  mapAdj phrase!"odd" (kk1 (C0 + 11)) "of a map between sets with a negation: `f (-a) = -f a` (Mathlib `Function.Odd`)",
  mapAdj phrase!"even" (kk1 (C0 + 12)) "of a map from a set with a negation: `f (-a) = f a` (Mathlib `Function.Even`)",
  { phrase := phrase!"antiperiodic with antiperiod $v$", prenominal := false, ty := PQ,
    pred := close <| lamT P (fun _ => tt) fun c => lamT PQ (fun _ => tt) fun f => kk2 (C0 + 13) f c,
    doc := "of a map from a set with an addition to a set with a negation: `f (x + c) = -f x` (Mathlib `Function.Antiperiodic`)" },
  { phrase := phrase!"with finite support", prenominal := false, ty := PQ, pred := mapP (kk1 (C0 + 15)),
    doc := "of a map to a set with a `0`: it is `0` outside a finite set (Mathlib `Function.HasFiniteSupport`)" },
  { phrase := phrase!"with finite multiplicative support", prenominal := false, ty := PQ, pred := mapP (kk1 (C0 + 16)),
    doc := "of a map to a set with a `1`: it is `1` outside a finite set (Mathlib `Function.HasFiniteMulSupport`)" },
  mapAdj phrase!"nonarchimedean" (kk1 (C0 + 17)) "of a map from a set with an addition to a linearly ordered set: `f (a + b) ≤ max (f a) (f b)` (Mathlib `IsNonarchimedean`)",
  preS phrase!"solid" (k1 (C0 + 19)) "of a subset of a lattice-ordered additive abelian group: with `x`, every `y` with `|y| ≤ |x|` (Mathlib `LatticeOrderedAddCommGroup.IsSolid`)"
  ]
-- «SegB2: notions»
def notions : List Notion := [
  { name := phrase!"set of conjugates of $v$", ty := P ⟶ SP, value := .constAt (C0 + 2) [P],
    doc := "of an element of a monoid: the elements conjugate to it (Mathlib `conjugatesOf`)" },
  { name := phrase!"set of additive conjugates of $v$", ty := P ⟶ SP, value := .constAt (C0 + 3) [P],
    doc := "of an element of an additive monoid (Mathlib `addConjugatesOf`)" },
  { name := phrase!"set of conjugates of elements of $v$", ty := SP ⟶ SP, value := .constAt (C0 + 4) [P],
    doc := "of a subset of a group: the conjugates of its elements (Mathlib `Group.conjugatesOfSet`)" },
  { name := phrase!"set of additive conjugates of elements of $v$", ty := SP ⟶ SP, value := .constAt (C0 + 5) [P],
    doc := "of a subset of an additive group (Mathlib `AddGroup.addConjugatesOfSet`)" },
  { name := phrase!"multiplicative support of $v$", ty := PQ ⟶ SP, value := .constAt (C0 + 14) [P, Q],
    doc := "of a map to a set with a `1`: the points where it is not `1` (Mathlib `Function.mulSupport`)" },
  { name := phrase!"solid closure of $v$", ty := SP ⟶ SP, value := .constAt (C0 + 20) [P],
    doc := "of a subset of a lattice-ordered additive abelian group: the `y` with `|y| ≤ |x|` for some `x` of it (Mathlib `LatticeOrderedAddCommGroup.solidClosure`)" },
  { name := phrase!"positive part of $v$", ty := P ⟶ P, value := .constAt (C0 + 21) [P],
    doc := "of an element of a lattice-ordered additive group: `a ⊔ 0` (Mathlib `a⁺`, `PosPart.posPart`)" },
  { name := phrase!"negative part of $v$", ty := P ⟶ P, value := .constAt (C0 + 22) [P],
    doc := "of an element of a lattice-ordered additive group: `(-a) ⊔ 0` (Mathlib `a⁻`, `NegPart.negPart`)" },
  { name := phrase!"nearest integer to $v$", ty := P ⟶ .real, value := .constAt (C0 + 23) [P],
    doc := "of an element of a floor ring: halves are rounded up (Mathlib `round`)" },
  { name := phrase!"floor of $v$", ty := P ⟶ .real, value := .constAt (C0 + 24) [P],
    doc := "of an element of a floor semiring: the greatest natural number at most it (Mathlib `⌊x⌋₊`, `Nat.floor`)" },
  { name := phrase!"ceiling of $v$", ty := P ⟶ .real, value := .constAt (C0 + 25) [P],
    doc := "of an element of a floor semiring: the least natural number at least it (Mathlib `⌈x⌉₊`, `Nat.ceil`)" },
  { name := phrase!"greatest common divisor of $v$ and $v$", ty := P ⟶ P ⟶ P, value := .constAt (C0 + 26) [P],
    doc := "of two elements of a euclidean domain, by the euclidean algorithm (Mathlib `EuclideanDomain.gcd`)" },
  { name := phrase!"least common multiple of $v$ and $v$", ty := P ⟶ P ⟶ P, value := .constAt (C0 + 27) [P],
    doc := "of two elements of a euclidean domain (Mathlib `EuclideanDomain.lcm`)" },
  { name := phrase!"quotient of $v$ on division by $v$", ty := P ⟶ P ⟶ P, value := .constAt (C0 + 28) [P],
    doc := "of two elements of a euclidean domain (Mathlib `a / b`, `EuclideanDomain.quotient`)" },
  { name := phrase!"remainder of $v$ on division by $v$", ty := P ⟶ P ⟶ P, value := .constAt (C0 + 29) [P],
    doc := "of two elements of a euclidean domain (Mathlib `a % b`, `EuclideanDomain.remainder`)" },
  { name := phrase!"normalization of $v$", ty := P ⟶ P, value := .constAt (C0 + 30) [P],
    doc := "of an element of a normalization monoid: its normal associate (Mathlib `normalize`)" },
  { name := phrase!"kleene star of $v$", ty := P ⟶ P, value := .constAt (C0 + 32) [P],
    doc := "of an element of a Kleene algebra (Mathlib `a∗`, `KStar.kstar`)" }
  ]
-- «SegB2: notations»
def methods : List Method := []
end SegB2
#guard SegB2.K0 == SegA2.K0 + SegA2.classes.length
#guard SegB2.C0 == SegA2.C0 + SegA2.table.length

namespace SegC2
/-- The number of the first class of the segment, and of its first constant. -/
def K0 : Nat := 475
def C0 : Nat := 470
-- «SegC2: classes»
def classes : List TyCon := [
  -- (round 2: further properties of topological and uniform spaces)
  { name := w!"noncompact", lean := w!"NoncompactSpace", needs := [13], prop := true },                       -- K0 + 0
  { name := w!"prespectral", lean := w!"PrespectralSpace", needs := [13], prop := true },                     -- K0 + 1
  { name := w!"hereditarily Lindelof", lean := w!"HereditarilyLindelofSpace", needs := [13], prop := true },  -- K0 + 2
  { name := w!"R0", lean := w!"R0Space", needs := [13], prop := true },                                       -- K0 + 3
  { name := w!"T5", lean := w!"T5Space", needs := [13], gives := [SegC1.K0 + 30], prop := true },             -- K0 + 4
  { name := w!"Tychonoff", lean := w!"T35Space", needs := [13], prop := true },                               -- K0 + 5
  { name := w!"Urysohn", lean := w!"T25Space", needs := [13], prop := true },                                 -- K0 + 6
  { name := w!"T6", lean := w!"T6Space", needs := [13], gives := [K0 + 4], prop := true },                    -- K0 + 7
  { name := w!"Jacobson space", lean := w!"JacobsonSpace", needs := [13], prop := true },                     -- K0 + 8
  { name := w!"compactly coherent", lean := w!"CompactlyCoherentSpace", needs := [13], prop := true },        -- K0 + 9
  { name := w!"countably compact", lean := w!"CountablyCompactSpace", needs := [13], prop := true },          -- K0 + 10
  { name := w!"perfect space", lean := w!"PerfectSpace", needs := [13], prop := true },                       -- K0 + 11
  { name := w!"Frechet-Urysohn", lean := w!"FrechetUrysohnSpace", needs := [13], prop := true },              -- K0 + 12
  { name := w!"spectral", lean := w!"SpectralSpace", needs := [13], gives := [K0 + 1, SegC1.K0 + 14, 16], prop := true }, -- K0 + 13
  { name := w!"strongly locally contractible", lean := w!"StronglyLocallyContractibleSpace", needs := [13], prop := true }, -- K0 + 14
  { name := w!"noetherian space", lean := w!"TopologicalSpace.NoetherianSpace", needs := [13], prop := true }, -- K0 + 15
  { name := w!"compactly generated space", lean := w!"CompactlyGeneratedSpace", needs := [13], prop := true }, -- K0 + 16
  { name := w!"discrete uniformity", lean := w!"DiscreteUniformity", needs := [144], prop := true },          -- K0 + 17
  { name := w!"nonarchimedean uniformity", lean := w!"IsUltraUniformity", needs := [144], prop := true },     -- K0 + 18
  { name := w!"left uniform group", lean := w!"IsLeftUniformGroup", needs := [144, 4], gives := [86], prop := true }, -- K0 + 19
  { name := w!"right uniform group", lean := w!"IsRightUniformGroup", needs := [144, 4], gives := [86], prop := true }, -- K0 + 20
  { name := w!"left uniform additive group", lean := w!"IsLeftUniformAddGroup", needs := [144, 168], gives := [88], prop := true }, -- K0 + 21
  { name := w!"right uniform additive group", lean := w!"IsRightUniformAddGroup", needs := [144, 168], gives := [88], prop := true }, -- K0 + 22
  { name := w!"nonarchimedean group", lean := w!"NonarchimedeanGroup", needs := [4, 13], gives := [86], prop := true }, -- K0 + 23
  { name := w!"Lipschitz addition", lean := w!"LipschitzAdd", needs := [197, 167], prop := true },            -- K0 + 24
  { name := w!"Lipschitz multiplication", lean := w!"LipschitzMul", needs := [197, 3], prop := true },        -- K0 + 25
  { name := w!"open units", lean := w!"IsOpenUnits", needs := [3, 13], prop := true },                        -- K0 + 26
  { name := w!"continuous star", lean := w!"ContinuousStar", needs := [13, SegB1.K0 + 49], prop := true },    -- K0 + 27
  { name := w!"Priestley space", lean := w!"PriestleySpace", needs := [32, 13], prop := true },               -- K0 + 28
  { name := w!"Lawson topology", lean := w!"Topology.IsLawson", needs := [32, 13], prop := true },            -- K0 + 29
  { name := w!"completable topological field", lean := w!"CompletableTopField", needs := [12, 144], prop := true }, -- K0 + 30
  -- (measurable structures, bornologies, normed structures, actions on spaces)
  { name := w!"measurable constant differences", lean := w!"MeasurableSub", needs := [85, 9], prop := true }, -- K0 + 31
  { name := w!"measurable joins", lean := w!"MeasurableSup₂", needs := [85, 81], prop := true },              -- K0 + 32
  { name := w!"measurable meets", lean := w!"MeasurableInf₂", needs := [85, 81], prop := true },              -- K0 + 33
  { name := w!"measurable diagonal", lean := w!"MeasurableEq", needs := [85], prop := true },                 -- K0 + 34
  { name := w!"bornology", lean := w!"Bornology" },                                                           -- K0 + 35
  { name := w!"bounded addition", lean := w!"BoundedAdd", needs := [197, 6], prop := true },                  -- K0 + 36
  { name := w!"bounded multiplication", lean := w!"BoundedMul", needs := [197, 0], prop := true },            -- K0 + 37
  { name := w!"bounded subtraction", lean := w!"BoundedSub", needs := [197, 9], prop := true },               -- K0 + 38
  { name := w!"normed affine space", lean := w!"NormedAddTorsor", args := [.par 1], needs := [197], argNeeds := [198], gives := [179] }, -- K0 + 39
  { name := w!"strictly convex", lean := w!"StrictConvexSpace", args := [.real], needs := [26, 27], prop := true }, -- K0 + 40
  { name := w!"uniformly convex", lean := w!"UniformConvexSpace", needs := [198], prop := true },             -- K0 + 41
  { name := w!"parallelogram identity", lean := w!"InnerProductSpaceable", needs := [26], prop := true },     -- K0 + 42
  { name := w!"summable geometric series", lean := w!"HasSummableGeomSeries", needs := [209], prop := true }, -- K0 + 43
  { name := w!"normed star group", lean := w!"NormedStarGroup", needs := [198, 229], prop := true },          -- K0 + 44
  { name := w!"proper action", lean := w!"ProperSMul", args := [.par 1], needs := [13, 178], argNeeds := [4, 13], prop := true }, -- K0 + 45
  { name := w!"minimal action", lean := w!"MulAction.IsMinimal", args := [.par 1], needs := [13, 178], argNeeds := [4], prop := true }, -- K0 + 46
  { name := w!"topologically transitive action", lean := w!"MulAction.IsTopologicallyTransitive", args := [.par 1], needs := [13, 178], argNeeds := [4], prop := true }, -- K0 + 47
  { name := w!"isometric action", lean := w!"IsIsometricSMul", args := [.par 1], needs := [196, 178], argNeeds := [4], prop := true }, -- K0 + 48
  { name := w!"properly discontinuous action", lean := w!"ProperlyDiscontinuousSMul", args := [.par 1], needs := [13, 178], argNeeds := [4], prop := true }, -- K0 + 49
  { name := w!"proper additive action", lean := w!"ProperVAdd", args := [.par 1], needs := [13, SegB1.K0 + 54], argNeeds := [168, 13], prop := true }, -- K0 + 50
  { name := w!"minimal additive action", lean := w!"AddAction.IsMinimal", args := [.par 1], needs := [13, SegB1.K0 + 54], argNeeds := [167], prop := true }, -- K0 + 51
  { name := w!"topologically transitive additive action", lean := w!"AddAction.IsTopologicallyTransitive", args := [.par 1], needs := [13, SegB1.K0 + 54], argNeeds := [167], prop := true }, -- K0 + 52
  { name := w!"isometric additive action", lean := w!"IsIsometricVAdd", args := [.par 1], needs := [196, SegB1.K0 + 54], argNeeds := [167], prop := true }, -- K0 + 53
  { name := w!"properly discontinuous additive action", lean := w!"ProperlyDiscontinuousVAdd", args := [.par 1], needs := [13, SegB1.K0 + 54], argNeeds := [167], prop := true }] -- K0 + 54
-- «SegC2: constants» `(type, TeX name, Lean name, the classes it needs)`
def table : List (Ty × Codes × Codes × List Ty) := [
  -- (round 2: subsets, points and maps of spaces; sets of a real normed space)
  (SP ⟶ .prop, w!"\\operatorname{Cobounded}", w!"Leanify.Types.IsCoboundedSet", [cls (K0 + 35)]),             -- C0 + 0
  (SP ⟶ .prop, w!"\\operatorname{QuasiSeparated}", w!"Leanify.Types.IsQuasiSeparatedSet", [cls 13]),          -- C0 + 1
  (SP ⟶ .prop, w!"\\operatorname{Preperfect}", w!"Leanify.Types.IsPreperfectSet", [cls 13]),                  -- C0 + 2
  (SP ⟶ SP ⟶ .prop, w!"\\operatorname{SeparatedNhds}", w!"Leanify.Types.SeparatedNhdsOf", [cls 13]),          -- C0 + 3
  (SP ⟶ .prop, w!"\\operatorname{SeqClosed}", w!"Leanify.Types.IsSeqClosedSet", [cls 13]),                    -- C0 + 4
  (SP ⟶ SP, w!"\\operatorname{seqcl}", w!"Leanify.Types.seqClosureOf", [cls 13]),                             -- C0 + 5
  (SP ⟶ SP ⟶ .prop, w!"\\operatorname{MetricSeparated}", w!"Leanify.Types.AreMetricSeparated", [cls 196]),    -- C0 + 6
  (SP ⟶ SP, w!"\\operatorname{coborder}", w!"Leanify.Types.coborderOf", [cls 13]),                            -- C0 + 7
  (P ⟶ SP, w!"\\operatorname{ic}", w!"Leanify.Types.irreducibleComponentOf", [cls 13]),                       -- C0 + 8
  (SP ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{JoinedIn}", w!"Leanify.Types.JoinedInOf", [cls 13]),                 -- C0 + 9
  (SP ⟶ P ⟶ SP, w!"\\operatorname{pc}", w!"Leanify.Types.pathComponentInOf", [cls 13]),                       -- C0 + 10
  (P ⟶ .prop, w!"\\operatorname{TopologicallyNilpotent}", w!"Leanify.Types.IsTopologicallyNilpotentElem", [cls 10, cls 13]), -- C0 + 11
  (PQ ⟶ .prop, w!"\\operatorname{StrictMap}", w!"Leanify.Types.IsStrictMapOf", [cls 13, cls 13 Q]),           -- C0 + 12
  (PQ ⟶ .prop, w!"\\operatorname{SeparatedMap}", w!"Leanify.Types.IsSeparatedMapOf", [cls 13]),               -- C0 + 13
  (PQ ⟶ .prop, w!"\\operatorname{LocallyInjective}", w!"Leanify.Types.IsLocallyInjectiveMap", [cls 13]),      -- C0 + 14
  (PQ ⟶ P ⟶ .prop, w!"\\operatorname{LowerSemicontinuousAt}", w!"Leanify.Types.LowerSemicontinuousAtOf", [cls 13, cls 32 Q]), -- C0 + 15
  (PQ ⟶ P ⟶ .prop, w!"\\operatorname{UpperSemicontinuousAt}", w!"Leanify.Types.UpperSemicontinuousAtOf", [cls 13, cls 32 Q]), -- C0 + 16
  (SP, w!"\\operatorname{GenericPoints}", w!"Leanify.Types.genericPointsOf", [cls 13]),                       -- C0 + 17
  (SP ⟶ .prop, w!"\\operatorname{BaireMeasurable}", w!"Leanify.Types.IsBaireMeasurableSet", [cls 13]),        -- C0 + 18
  (P ⟶ SP ⟶ .prop, w!"\\operatorname{StarConvex}", w!"Leanify.Types.IsStarConvexAt", [cls 26, clsR 27]),      -- C0 + 19
  (SP ⟶ .prop, w!"\\operatorname{StrictConvex}", w!"Leanify.Types.IsStrictConvexSet", [cls 26, clsR 27]),     -- C0 + 20
  (SP ⟶ .prop, w!"\\operatorname{Balanced}", w!"Leanify.Types.IsBalancedSet", [cls 26, clsR 27]),             -- C0 + 21
  (SP ⟶ .prop, w!"\\operatorname{Absorbent}", w!"Leanify.Types.IsAbsorbentSet", [cls 26, clsR 27]),           -- C0 + 22
  (SP ⟶ P ⟶ .real, w!"\\operatorname{gauge}", w!"Leanify.Types.gaugeOf", [cls 26, clsR 27])]                  -- C0 + 23
-- «SegC2: nouns of types»
def kinds : List Noun := [
  -- (nouns, not adjectives, where the adjective is one of rings, fields or groups too)
  kind phrase!"Jacobson space" phrase!"Jacobson spaces" [13, K0 + 8] "a topological space in which every closed set is the closure of its closed points (Mathlib `JacobsonSpace`)",
  kind phrase!"Jacobson topological space" phrase!"Jacobson topological spaces" [13, K0 + 8] "(Mathlib `JacobsonSpace`)",
  kind phrase!"perfect space" phrase!"perfect spaces" [13, K0 + 11] "a topological space without isolated points (Mathlib `PerfectSpace`)",
  kind phrase!"perfect topological space" phrase!"perfect topological spaces" [13, K0 + 11] "(Mathlib `PerfectSpace`)",
  kind phrase!"noetherian space" phrase!"noetherian spaces" [13, K0 + 15] "a topological space whose open sets satisfy the ascending chain condition (Mathlib `TopologicalSpace.NoetherianSpace`)",
  kind phrase!"noetherian topological space" phrase!"noetherian topological spaces" [13, K0 + 15] "(Mathlib `TopologicalSpace.NoetherianSpace`)",
  kind phrase!"left uniform group" phrase!"left uniform groups" [144, 4, K0 + 19] "a group with a uniformity that is its left uniformity as a topological group (Mathlib `IsLeftUniformGroup`)",
  kind phrase!"right uniform group" phrase!"right uniform groups" [144, 4, K0 + 20] "a group with a uniformity that is its right uniformity as a topological group (Mathlib `IsRightUniformGroup`)",
  kind phrase!"left uniform additive group" phrase!"left uniform additive groups" [144, 168, K0 + 21] "(Mathlib `IsLeftUniformAddGroup`)",
  kind phrase!"right uniform additive group" phrase!"right uniform additive groups" [144, 168, K0 + 22] "(Mathlib `IsRightUniformAddGroup`)",
  kind phrase!"nonarchimedean group" phrase!"nonarchimedean groups" [13, 4, K0 + 23] "a topological group in which every neighbourhood of `1` contains an open subgroup (Mathlib `NonarchimedeanGroup`)",
  kind phrase!"Priestley space" phrase!"Priestley spaces" [13, 33, K0 + 28] "an ordered topological space in which two points with `x ≰ y` are separated by a clopen upper set (Mathlib `PriestleySpace`)",
  kind phrase!"completable topological field" phrase!"completable topological fields" [12, 144, K0 + 30] "a field with a separated uniformity whose completion is a field (Mathlib `CompletableTopField`)",
  kind phrase!"space with a continuous star" phrase!"spaces with a continuous star" [13, SegB1.K0 + 49, K0 + 27] "a topological space with an operation `star` that is continuous (Mathlib `TopologicalSpace`, `Star`, `ContinuousStar`)",
  kind phrase!"measurable lattice" phrase!"measurable lattices" [85, 81, K0 + 32, K0 + 33] "a lattice with a measurable structure in which the join and the meet are measurable (Mathlib `MeasurableSup₂`, `MeasurableInf₂`)",
  kind phrase!"bornological set" phrase!"bornological sets" [K0 + 35] "a set with a bornology: a family of bounded subsets (Mathlib `Bornology`)",
  kind phrase!"set with a bornology" phrase!"sets with a bornology" [K0 + 35] "(Mathlib `Bornology`)",
  kindOver phrase!"normed affine space" phrase!"normed affine spaces" [cls 197, clsOver (K0 + 39) Q] "over a seminormed group `V` of the article: an affine space with a distance `d(p, q) = ‖p - q‖` (Mathlib `NormedAddTorsor V P`)",
  kind phrase!"normed group with the parallelogram law" phrase!"normed groups with the parallelogram law" [26, K0 + 42] "a normed group whose norm satisfies `‖x + y‖² + ‖x - y‖² = 2 (‖x‖² + ‖y‖²)` (Mathlib `NormedAddCommGroup`, `InnerProductSpaceable`)",
  kind phrase!"normed star group" phrase!"normed star groups" [198, 229, K0 + 44] "a seminormed group with a star that does not increase the norm (Mathlib `NormedStarGroup`)",
  kindOver phrase!"proper action set" phrase!"proper action sets" [cls 13, clsOver 178 Q, clsOver (K0 + 45) Q] "over a topological group `G` of the article: a space with a proper action of `G` in the sense of Bourbaki (Mathlib `ProperSMul G X`)",
  kindOver phrase!"minimal action set" phrase!"minimal action sets" [cls 13, clsOver 178 Q, clsOver (K0 + 46) Q] "over a group `G` of the article: a space with an action of `G` all of whose orbits are dense (Mathlib `MulAction.IsMinimal G X`)",
  kindOver phrase!"topologically transitive action set" phrase!"topologically transitive action sets" [cls 13, clsOver 178 Q, clsOver (K0 + 47) Q] "over a group `G` of the article: for nonempty open `U`, `V` some `g • U` meets `V` (Mathlib `MulAction.IsTopologicallyTransitive G X`)",
  kindOver phrase!"isometric action set" phrase!"isometric action sets" [cls 196, clsOver 178 Q, clsOver (K0 + 48) Q] "over a group `G` of the article: a (pseudo)metric space on which `G` acts by isometries (Mathlib `IsIsometricSMul G X`)",
  kindOver phrase!"properly discontinuous action set" phrase!"properly discontinuous action sets" [cls 13, clsOver 178 Q, clsOver (K0 + 49) Q] "over a group `G` of the article: for compact `K`, `L` only finitely many `g • K` meet `L` (Mathlib `ProperlyDiscontinuousSMul G X`)",
  kindOver phrase!"proper additive action set" phrase!"proper additive action sets" [cls 13, clsOver (SegB1.K0 + 54) Q, clsOver (K0 + 50) Q] "over a topological additive group `G` of the article (Mathlib `ProperVAdd G X`)",
  kindOver phrase!"minimal additive action set" phrase!"minimal additive action sets" [cls 13, clsOver (SegB1.K0 + 54) Q, clsOver (K0 + 51) Q] "over an additive monoid `G` of the article: every orbit is dense (Mathlib `AddAction.IsMinimal G X`)",
  kindOver phrase!"topologically transitive additive action set" phrase!"topologically transitive additive action sets" [cls 13, clsOver (SegB1.K0 + 54) Q, clsOver (K0 + 52) Q] "(Mathlib `AddAction.IsTopologicallyTransitive G X`)",
  kindOver phrase!"isometric additive action set" phrase!"isometric additive action sets" [cls 196, clsOver (SegB1.K0 + 54) Q, clsOver (K0 + 53) Q] "over an additive monoid `G` of the article: `G` acts by isometries (Mathlib `IsIsometricVAdd G X`)",
  kindOver phrase!"properly discontinuous additive action set" phrase!"properly discontinuous additive action sets" [cls 13, clsOver (SegB1.K0 + 54) Q, clsOver (K0 + 54) Q] "(Mathlib `ProperlyDiscontinuousVAdd G X`)"]
/-- A phrase after a noun of types (`a space $X$ with open units`, `$X$ has open units`): the
type has the class `c` too. -/
def kindWith (p : Phrase) (c : Nat) (doc : String) : Modifier :=
  { phrase := p, prenominal := false, ty := .kind 0, doc, pred := .lam (.kind 0) .tt (.inst (cls c)) }
-- «SegC2: modifiers of nouns of types»
def kindMods : List Modifier := [
  kindAdj phrase!"noncompact" (K0 + 0) "of a topological space: it is not compact (Mathlib `NoncompactSpace`)",
  kindAdj phrase!"prespectral" (K0 + 1) "of a topological space: its compact open sets are a basis (Mathlib `PrespectralSpace`)",
  kindAdj phrase!"hereditarily lindelöf" (K0 + 2) "of a topological space: every subset is Lindelöf (Mathlib `HereditarilyLindelofSpace`)",
  kindAdj phrase!"hereditarily lindelof" (K0 + 2) "(Mathlib `HereditarilyLindelofSpace`)",
  kindAdj [PItem.m [.id [82], .sym 95, .digit 0]] (K0 + 3) "`$R_0$`: specialization is symmetric (Mathlib `R0Space`)",
  kindAdj [PItem.m [.id [82], .sym 95, .digit 0], PItem.w w!"-"] (K0 + 3) "`an $R_0$-space` (Mathlib `R0Space`)",
  kindAdj [PItem.m [.id [84], .sym 95, .digit 5]] (K0 + 4) "`$T_5$`: completely normal and `$T_1$` (Mathlib `T5Space`)",
  kindAdj [PItem.m [.id [84], .sym 95, .digit 5], PItem.w w!"-"] (K0 + 4) "`a $T_5$-space` (Mathlib `T5Space`)",
  kindAdj phrase!"Tychonoff" (K0 + 5) "of a topological space: completely regular and `$T_0$` (Mathlib `T35Space`)",
  kindAdj phrase!"Urysohn" (K0 + 6) "of a topological space: two distinct points have disjoint closed neighbourhoods (Mathlib `T25Space`)",
  kindAdj [PItem.m [.id [84], .sym 95, .digit 6]] (K0 + 7) "`$T_6$`: perfectly normal and `$T_0$` (Mathlib `T6Space`)",
  kindAdj [PItem.m [.id [84], .sym 95, .digit 6], PItem.w w!"-"] (K0 + 7) "`a $T_6$-space` (Mathlib `T6Space`)",
  kindAdj phrase!"compactly coherent" (K0 + 9) "of a topological space: a set is open when its trace on every compact set is (Mathlib `CompactlyCoherentSpace`)",
  kindAdj phrase!"countably compact" (K0 + 10) "of a topological space: every countable open cover has a finite subcover (Mathlib `CountablyCompactSpace`)",
  kindAdj phrase!"fréchet-urysohn" (K0 + 12) "of a topological space: the closure of a set is its sequential closure (Mathlib `FrechetUrysohnSpace`)",
  kindAdj phrase!"frechet-urysohn" (K0 + 12) "(Mathlib `FrechetUrysohnSpace`)",
  kindAdj phrase!"spectral" (K0 + 13) "of a topological space: `$T_0$`, compact, sober, quasi-separated and prespectral (Mathlib `SpectralSpace`)",
  kindAdj phrase!"strongly locally contractible" (K0 + 14) "of a topological space: every point has a basis of contractible neighbourhoods (Mathlib `StronglyLocallyContractibleSpace`)",
  kindAdj phrase!"compactly generated" (K0 + 16) "of a topological space: a set is closed when its preimage under every continuous map from a compact Hausdorff space is (Mathlib `CompactlyGeneratedSpace`)",
  kindWith phrase!"with the discrete uniformity" (K0 + 17) "of a uniform space: its uniformity is the finest one (Mathlib `DiscreteUniformity`)",
  kindWith phrase!"with a nonarchimedean uniformity" (K0 + 18) "of a uniform space: the uniformity has a basis of equivalence relations (Mathlib `IsUltraUniformity`)",
  kindWith phrase!"with Lipschitz addition" (K0 + 24) "of a (pseudo)metric space with an addition: `(x, y) ↦ x + y` is Lipschitz (Mathlib `LipschitzAdd`)",
  kindWith phrase!"with Lipschitz multiplication" (K0 + 25) "of a (pseudo)metric space with a multiplication: `(x, y) ↦ x y` is Lipschitz (Mathlib `LipschitzMul`)",
  kindWith phrase!"with open units" (K0 + 26) "of a monoid with a topology: its units are an open set, with the subspace topology (Mathlib `IsOpenUnits`)",
  kindWith phrase!"with continuous star" (K0 + 27) "of a topological space with a star: `x ↦ star x` is continuous (Mathlib `ContinuousStar`)",
  kindWith phrase!"with the Lawson topology" (K0 + 29) "of a topological space with a preorder: the join of the Scott and the lower topology (Mathlib `Topology.IsLawson`)",
  kindWith phrase!"with measurable constant differences" (K0 + 31) "of a measurable space with a subtraction: `x ↦ c - x` and `x ↦ x - c` are measurable for every `c` (Mathlib `MeasurableSub`)",
  kindWith phrase!"with measurable joins" (K0 + 32) "of a lattice with a measurable structure: `(a, b) ↦ a ⊔ b` is measurable (Mathlib `MeasurableSup₂`)",
  kindWith phrase!"with measurable meets" (K0 + 33) "of a lattice with a measurable structure: `(a, b) ↦ a ⊓ b` is measurable (Mathlib `MeasurableInf₂`)",
  kindWith phrase!"with measurable diagonal" (K0 + 34) "of a measurable space: the diagonal of its square is measurable (Mathlib `MeasurableEq`)",
  kindWith phrase!"with bounded addition" (K0 + 36) "of a (pseudo)metric space with an addition: the sum of two bounded sets is bounded (Mathlib `BoundedAdd`)",
  kindWith phrase!"with bounded multiplication" (K0 + 37) "of a (pseudo)metric space with a multiplication: the product of two bounded sets is bounded (Mathlib `BoundedMul`)",
  kindWith phrase!"with bounded subtraction" (K0 + 38) "of a (pseudo)metric space with a subtraction: the difference of two bounded sets is bounded (Mathlib `BoundedSub`)",
  { phrase := phrase!"strictly convex", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsR (K0 + 40))),
    doc := "of a real normed space: its closed balls are strictly convex (Mathlib `StrictConvexSpace ℝ E`)" },
  kindAdj phrase!"uniformly convex" (K0 + 41) "of a seminormed group: unit vectors that are far apart have a midpoint of norm well below `1` (Mathlib `UniformConvexSpace`)",
  { phrase := phrase!"with the parallelogram law", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 42))),
    doc := "of a normed group: `‖x + y‖² + ‖x - y‖² = 2 (‖x‖² + ‖y‖²)` (Mathlib `InnerProductSpaceable`)" },
  kindWith phrase!"with summable geometric series" (K0 + 43) "of a normed ring: the geometric series of every element of norm below `1` is summable (Mathlib `HasSummableGeomSeries`)"]
-- «SegC2: nouns»
def nouns : List Noun := [
  -- (nouns, not adjectives: the words are adjectives of spaces too)
  subsetNoun phrase!"quasi-separated subset" phrase!"quasi-separated subsets" (k1 (C0 + 1)) "of a topological space: the intersection of two compact open subsets of it is compact (Mathlib `IsQuasiSeparated`)",
  subsetNoun phrase!"quasi-separated set" phrase!"quasi-separated sets" (k1 (C0 + 1)) "(Mathlib `IsQuasiSeparated`)",
  subsetNoun phrase!"strictly convex set" phrase!"strictly convex sets" (k1 (C0 + 20)) "of a real normed space: the open segment between two of its points lies in its interior (Mathlib `StrictConvex ℝ`)",
  subsetNoun phrase!"strictly convex subset" phrase!"strictly convex subsets" (k1 (C0 + 20)) "(Mathlib `StrictConvex ℝ`)",
  mapNoun phrase!"strict map" phrase!"strict maps" (kk1 (C0 + 12)) "of topological spaces: the map onto its range is open (Mathlib `Topology.IsStrictMap`)"]
-- «SegC2: modifiers»
def mods : List Modifier := [
  preS phrase!"cobounded" (k1 (C0 + 0)) "of a subset of a set with a bornology: its complement is bounded (Mathlib `Bornology.IsCobounded`)",
  preS phrase!"preperfect" (k1 (C0 + 2)) "of a subset of a topological space: each of its points is an accumulation point of it (Mathlib `Preperfect`)",
  { phrase := phrase!"separated from $v$ by neighbourhoods", prenominal := false, ty := SP,
    pred := close <| lamT SP (fun _ => tt) fun t => lamT SP (fun _ => tt) fun s => k2 (C0 + 3) s t,
    doc := "of two subsets of a topological space: they have disjoint open neighbourhoods (Mathlib `SeparatedNhds`)" },
  { phrase := phrase!"separated from $v$ by neighborhoods", prenominal := false, ty := SP,
    pred := close <| lamT SP (fun _ => tt) fun t => lamT SP (fun _ => tt) fun s => k2 (C0 + 3) s t,
    doc := "(Mathlib `SeparatedNhds`)" },
  preS phrase!"sequentially closed" (k1 (C0 + 4)) "of a subset of a topological space: the limit of a convergent sequence in it is in it (Mathlib `IsSeqClosed`)",
  { phrase := phrase!"metrically separated from $v$", prenominal := false, ty := SP,
    pred := close <| lamT SP (fun _ => tt) fun t => lamT SP (fun _ => tt) fun s => k2 (C0 + 6) s t,
    doc := "of two subsets of a (pseudo)metric space: the distances between their points are bounded below by a positive number (Mathlib `Metric.AreSeparated`)" },
  { phrase := phrase!"joined to $v$ by a path in $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun b => lamT SP (fun _ => tt) fun s => lamT P (fun _ => tt) fun a => app (k2 (C0 + 9) s a) b,
    doc := "of two points and a subset of a topological space: there is a path in the subset from the one to the other (Mathlib `JoinedIn`)" },
  elemAdj phrase!"topologically nilpotent" (k1 (C0 + 11)) "of an element of a ring with a topology: its powers tend to `0` (Mathlib `IsTopologicallyNilpotent`)",
  mapAdj phrase!"separated" (kk1 (C0 + 13)) "of a map on a topological space: two distinct points with the same value have disjoint neighbourhoods (Mathlib `IsSeparatedMap`)",
  mapAdj phrase!"locally injective" (kk1 (C0 + 14)) "of a map on a topological space: every point has a neighbourhood on which it is injective (Mathlib `IsLocallyInjective`)",
  { phrase := phrase!"lower semicontinuous at $v$", prenominal := false, ty := PQ,
    pred := close <| lamT P (fun _ => tt) fun x => lamT PQ (fun _ => tt) fun f => kk2 (C0 + 15) f x,
    doc := "of a map from a topological space to an ordered set, and a point (Mathlib `LowerSemicontinuousAt`)" },
  { phrase := phrase!"upper semicontinuous at $v$", prenominal := false, ty := PQ,
    pred := close <| lamT P (fun _ => tt) fun x => lamT PQ (fun _ => tt) fun f => kk2 (C0 + 16) f x,
    doc := "of a map from a topological space to an ordered set, and a point (Mathlib `UpperSemicontinuousAt`)" },
  preS phrase!"Baire measurable" (k1 (C0 + 18)) "of a subset of a topological space: it differs from a Borel set by a meagre set (Mathlib `BaireMeasurableSet`)",
  { phrase := phrase!"star-convex at $v$", prenominal := false, ty := SP,
    pred := close <| lamT P (fun _ => tt) fun x => lamT SP (fun _ => tt) fun s => k2 (C0 + 19) x s,
    doc := "of a subset of a real normed space and a point: the segment from the point to each point of the set lies in the set (Mathlib `StarConvex ℝ x s`)" },
  preS phrase!"balanced" (k1 (C0 + 21)) "of a subset of a real normed space: `a • s ⊆ s` for every real `a` with `|a| ≤ 1` (Mathlib `Balanced ℝ`)",
  preS phrase!"absorbent" (k1 (C0 + 22)) "of a subset of a real normed space: every point lies in all large multiples of it (Mathlib `Absorbent ℝ`)",
  preS phrase!"absorbing" (k1 (C0 + 22)) "(Mathlib `Absorbent ℝ`)"]
-- «SegC2: notions»
def notions : List Notion := [
  { name := phrase!"sequential closure of $v$", ty := SP ⟶ SP, value := .constAt (C0 + 5) [P],
    doc := "of a subset of a topological space: the limits of the convergent sequences in it (Mathlib `seqClosure`)" },
  { name := phrase!"coborder of $v$", ty := SP ⟶ SP, value := .constAt (C0 + 7) [P],
    doc := "of a subset of a topological space: the complement of `closure s \\ s`, the largest set in which it is closed (Mathlib `coborder`)" },
  { name := phrase!"irreducible component of $v$", ty := P ⟶ SP, value := .constAt (C0 + 8) [P],
    doc := "of a point of a topological space: a maximal irreducible set that contains it (Mathlib `irreducibleComponent`)" },
  { name := phrase!"path component of $v$ in $v$", ty := P ⟶ SP ⟶ SP,
    value := close <| lamT P (fun _ => tt) fun x => lamT SP (fun _ => tt) fun s => k2 (C0 + 10) s x,
    doc := "of a point and a subset of a topological space: the points joined to it by a path in the subset (Mathlib `pathComponentIn`)" },
  { name := phrase!"set of generic points of $v$", ty := SP ⟶ SP, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 17),
    doc := "of a topological space: the points whose closure is an irreducible component (Mathlib `genericPoints`)" },
  { name := phrase!"gauge of $v$ at $v$", ty := SP ⟶ P ⟶ .real, value := .constAt (C0 + 23) [P],
    doc := "of a subset of a real normed space and a point: the infimum of the `r > 0` with the point in `r • s`, the Minkowski functional (Mathlib `gauge s x`)" }]
-- «SegC2: notations»
def methods : List Method := []
end SegC2
#guard SegC2.K0 == SegB2.K0 + SegB2.classes.length
#guard SegC2.C0 == SegB2.C0 + SegB2.table.length

namespace SegD2
/-- The number of the first class of the segment, and of its first constant. -/
def K0 : Nat := 530
def C0 : Nat := 494
-- «SegD2: classes»
def classes : List TyCon := [
  { name := w!"differential ring", lean := w!"Differential", needs := [11] }, -- K0 + 0
  { name := w!"binomial ring", lean := w!"BinomialRing", needs := [11] }, -- K0 + 1
  { name := w!"CM field", lean := w!"NumberField.IsCMField", needs := [12, 58], prop := true }, -- K0 + 2
  { name := w!"rank-nullity theorem", lean := w!"Leanify.Types.HasRankNullityType", needs := [10], prop := true }, -- K0 + 3
  { name := w!"prevaluation ring", lean := w!"PreValuationRing", needs := [0], prop := true }, -- K0 + 4
  { name := w!"finite Krull dimension", lean := w!"FiniteRingKrullDim", needs := [11], prop := true }, -- K0 + 5
  { name := w!"well-founded divisibility", lean := w!"WfDvdMonoid", needs := [11], prop := true }, -- K0 + 6
  { name := w!"Coxeter group", lean := w!"IsCoxeterGroup", needs := [4], prop := true }, -- K0 + 7
  { name := w!"torsion monoid", lean := w!"Leanify.Types.IsMulTorsionType", needs := [3], prop := true }, -- K0 + 8
  { name := w!"torsion additive monoid", lean := w!"Leanify.Types.IsAddTorsionType", needs := [167], prop := true }, -- K0 + 9
  { name := w!"virtually nilpotent", lean := w!"Leanify.Types.IsVirtuallyNilpotentGroup", needs := [4], prop := true }, -- K0 + 10
  { name := w!"virtually nilpotent additive group", lean := w!"Leanify.Types.IsVirtuallyNilpotentAddGroup", needs := [168], prop := true }, -- K0 + 11
  { name := w!"virtually cyclic additive group", lean := w!"AddGroup.IsVirtuallyAddCyclic", needs := [168], prop := true }, -- K0 + 12
  { name := w!"free additive group", lean := w!"IsFreeAddGroup", needs := [168], prop := true }, -- K0 + 13
  { name := w!"additive Klein four-group", lean := w!"IsAddKleinFour", needs := [168], prop := true }, -- K0 + 14
  { name := w!"finite exponent", lean := w!"Leanify.Types.HasFiniteExponent", needs := [3], prop := true }, -- K0 + 15
  { name := w!"finite additive exponent", lean := w!"Leanify.Types.HasFiniteAddExponent", needs := [167], prop := true }, -- K0 + 16
  { name := w!"abelian extension", lean := w!"IsAbelianGalois", args := [.par 1], needs := [12, 37], argNeeds := [12], prop := true }, -- K0 + 17
  { name := w!"standard smooth algebra", lean := w!"Algebra.IsStandardSmooth", args := [.par 1], needs := [11, 37], argNeeds := [11], prop := true }, -- K0 + 18
  { name := w!"standard etale algebra", lean := w!"Algebra.IsStandardEtale", args := [.par 1], needs := [11, 37], argNeeds := [11], prop := true }, -- K0 + 19
  { name := w!"going down", lean := w!"Algebra.HasGoingDown", args := [.par 1], needs := [11, 37], argNeeds := [11], prop := true }, -- K0 + 20
  { name := w!"going up", lean := w!"Algebra.HasGoingUp", args := [.par 1], needs := [11, 37], argNeeds := [11], prop := true }, -- K0 + 21
  { name := w!"geometrically reduced algebra", lean := w!"Algebra.IsGeometricallyReduced", args := [.par 1], needs := [37], argNeeds := [11], prop := true }, -- K0 + 22
  { name := w!"finite transcendence degree", lean := w!"FinTrdeg", args := [.par 1], needs := [12, 37], argNeeds := [12], prop := true }, -- K0 + 23
  { name := w!"unramified at the infinite places", lean := w!"IsUnramifiedAtInfinitePlaces", args := [.par 1], needs := [12, 37], argNeeds := [12], prop := true }, -- K0 + 24
  { name := w!"module of finite length", lean := w!"Leanify.Types.IsFiniteLengthModule", args := [.par 1], needs := [35], argNeeds := [10], prop := true }, -- K0 + 25
  { name := w!"isotypic module", lean := w!"Leanify.Types.IsIsotypicModule", args := [.par 1], needs := [35], argNeeds := [10], prop := true }, -- K0 + 26
  { name := w!"Lasker module", lean := w!"Leanify.Types.IsLaskerModule", args := [.par 1], needs := [35], argNeeds := [11], prop := true }, -- K0 + 27
  { name := w!"principal module", lean := w!"Module.IsPrincipal", args := [.par 1], needs := [35], argNeeds := [10], prop := true }, -- K0 + 28
  { name := w!"quasi-preprimitive action", lean := w!"MulAction.IsQuasiPreprimitive", args := [.par 1], needs := [178], argNeeds := [4], prop := true }, -- K0 + 29
  { name := w!"quasi-preprimitive additive action", lean := w!"AddAction.IsQuasiPreprimitive", args := [.par 1], needs := [SegB1.K0 + 54], argNeeds := [168], prop := true } -- K0 + 30
]
-- «SegD2: constants» `(type, TeX name, Lean name, the classes it needs)`
def table : List (Ty × Codes × Codes × List Ty) := [
  (P ⟶ P ⟶ .prop, w!"\\operatorname{ConjRoot}", w!"Leanify.Types.IsConjRootOver", [cls 11 Q, cls 10, clsOver 37 Q]), -- C0 + 0
  (P ⟶ .prop, w!"\\operatorname{StronglyTranscendental}", w!"Leanify.Types.IsStronglyTranscendentalOver", [cls 11 Q, cls 11, clsOver 37 Q]), -- C0 + 1
  (P ⟶ .prop, w!"\\operatorname{AlmostIntegral}", w!"Leanify.Types.IsAlmostIntegralOver", [cls 11 Q, cls 11, clsOver 37 Q]), -- C0 + 2
  (P ⟶ .prop, w!"\\operatorname{Primitive}", w!"Leanify.Types.IsPrimitiveElemOver", [cls 11 Q, cls 10, clsOver 236 Q]), -- C0 + 3
  (P ⟶ P, w!"\\operatorname{logDeriv}", w!"Leanify.Types.logDerivOf", [cls 12, cls (K0 + 0)]), -- C0 + 4
  (.real ⟶ .prop, w!"\\operatorname{KrullDimLE}", w!"Leanify.Types.RingKrullDimLEOf", [cls 11]), -- C0 + 5
  (.real, w!"\\operatorname{disc}", w!"Leanify.Types.nfDiscrOf", [cls 12]), -- C0 + 6
  (.real, w!"\\operatorname{unitRank}", w!"Leanify.Types.nfUnitRankOf", [cls 12]), -- C0 + 7
  (.real, w!"r_1", w!"Leanify.Types.nfRealPlacesOf", [cls 12]), -- C0 + 8
  (.real, w!"r_2", w!"Leanify.Types.nfComplexPlacesOf", [cls 12]), -- C0 + 9
  (.real, w!"\\operatorname{Reg}", w!"Leanify.Types.nfRegulatorOf", [cls 12]), -- C0 + 10
  (.real, w!"w", w!"Leanify.Types.nfTorsionOrderOf", [cls 12]), -- C0 + 11
  (P ⟶ .real, w!"\\operatorname{house}", w!"Leanify.Types.nfHouseOf", [cls 12]), -- C0 + 12
  (.real, w!"h", w!"Leanify.Types.nfClassNumberOf", [cls 12]), -- C0 + 13
  (P ⟶ .real, w!"\\operatorname{nilpotencyIndex}", w!"Leanify.Types.nilpotencyIndexOf", [cls 3, cls 7]), -- C0 + 14
  (P ⟶ .prop, w!"\\operatorname{RadicalElement}", w!"Leanify.Types.IsRadicalElem", [cls 3]), -- C0 + 15
  (SP ⟶ SP ⟶ .prop, w!"\\operatorname{Complement}", w!"Leanify.Types.IsComplementOf", [cls 4]), -- C0 + 16
  (SP ⟶ SP ⟶ .prop, w!"\\operatorname{Complement}", w!"Leanify.Types.IsAddComplementOf", [cls 168]), -- C0 + 17
  (P ⟶ SP ⟶ SP ⟶ SP, w!"\\operatorname{doubleCoset}", w!"Leanify.Types.doubleCosetOf", [cls 0]), -- C0 + 18
  (SP ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{LeftCosetEquivalent}", w!"Leanify.Types.LeftCosetEquivalenceOf", [cls 0]), -- C0 + 19
  (SP ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{RightCosetEquivalent}", w!"Leanify.Types.RightCosetEquivalenceOf", [cls 0]), -- C0 + 20
  (.real, w!"\\operatorname{commProb}", w!"Leanify.Types.commProbOf", [cls 0]), -- C0 + 21
  (.real, w!"\\operatorname{freeRank}", w!"Leanify.Types.freeRankOf", [cls 5]), -- C0 + 22
  (SP ⟶ .prop, w!"\\operatorname{Semilinear}", w!"Leanify.Types.IsSemilinearSetOf", [cls 169]), -- C0 + 23
  (SP ⟶ .prop, w!"\\operatorname{TrivialBlock}", w!"Leanify.Types.IsTrivialBlockOf", []), -- C0 + 24
  (SP ⟶ .prop, w!"\\operatorname{FixedBlock}", w!"Leanify.Types.IsFixedBlockOf", [cls 4 Q, clsOver 178 Q]), -- C0 + 25
  (SP ⟶ .prop, w!"\\operatorname{InvariantBlock}", w!"Leanify.Types.IsInvariantBlockOf", [cls 4 Q, clsOver 178 Q]), -- C0 + 26
  (SP, w!"\\operatorname{Fix}", w!"Leanify.Types.addFixedPointsOf", [cls 167 Q, clsOver (SegB1.K0 + 54) Q]), -- C0 + 27
  (SP ⟶ .prop, w!"\\operatorname{FixedBlock}", w!"Leanify.Types.IsAddFixedBlockOf", [cls 167 Q, clsOver (SegB1.K0 + 54) Q]), -- C0 + 28
  (SP ⟶ .prop, w!"\\operatorname{InvariantBlock}", w!"Leanify.Types.IsAddInvariantBlockOf", [cls 167 Q, clsOver (SegB1.K0 + 54) Q]), -- C0 + 29
  (.prop, w!"\\operatorname{IntegrallyClosedIn}", w!"Leanify.Types.IsIntegrallyClosedInOf", [cls 11, cls 11 Q, clsOver 37 P Q]) -- C0 + 30
]
-- «SegD2: nouns of types»
def kinds : List Noun := [
  kind phrase!"differential ring" phrase!"differential rings" [11, K0 + 0] "a commutative ring with a derivation (Mathlib `Differential`)",
  kind phrase!"differential field" phrase!"differential fields" [12, K0 + 0] "a field with a derivation (Mathlib `Field`, `Differential`)",
  kind phrase!"binomial ring" phrase!"binomial rings" [11, K0 + 1] "a commutative ring in which `a (a - 1) ⋯ (a - n + 1)` is divisible by `n!`, with the quotient (Mathlib `BinomialRing`)",
  kind phrase!"cm field" phrase!"cm fields" [12, 58, 103, K0 + 2] "a number field that is a totally complex quadratic extension of its maximal real subfield (Mathlib `NumberField.IsCMField`)",
  kind phrase!"prevaluation ring" phrase!"prevaluation rings" [11, K0 + 4] "a commutative ring in which of any two elements one divides the other (Mathlib `PreValuationRing`)",
  kind phrase!"coxeter group" phrase!"coxeter groups" [4, K0 + 7] "a group that has a presentation by reflections and the orders of their products (Mathlib `IsCoxeterGroup`)",
  kind phrase!"torsion group" phrase!"torsion groups" [4, K0 + 8] "a group in which every element has finite order (Mathlib `IsMulTorsion`)",
  kind phrase!"torsion monoid" phrase!"torsion monoids" [3, K0 + 8] "a monoid in which every element has finite order (Mathlib `IsMulTorsion`)",
  kind phrase!"torsion additive group" phrase!"torsion additive groups" [168, K0 + 9] "an additive group in which every element has finite additive order (Mathlib `IsAddTorsion`)",
  kind phrase!"torsion additive monoid" phrase!"torsion additive monoids" [167, K0 + 9] "(Mathlib `IsAddTorsion`)",
  kind phrase!"free additive group" phrase!"free additive groups" [168, K0 + 13] "an additive group that is free on a set of generators (Mathlib `IsFreeAddGroup`)",
  kind phrase!"additive klein four-group" phrase!"additive klein four-groups" [168, K0 + 14] "an additive group with four elements, all of order at most two (Mathlib `IsAddKleinFour`)",
  { kindOf phrase!"abelian extension" phrase!"abelian extensions" [cls 12, clsOver 37 Q, clsOver (K0 + 17) Q] "of a field `K` of the article: a Galois extension with an abelian Galois group (Mathlib `IsAbelianGalois K L`)" with arg := some ([w!"of", w!"over"], .kind 1, .tt) },
  { kindOf phrase!"abelian galois extension" phrase!"abelian galois extensions" [cls 12, clsOver 37 Q, clsOver (K0 + 17) Q] "as `abelian extension`" with arg := some ([w!"of", w!"over"], .kind 1, .tt) }
]
-- «SegD2: modifiers of nouns of types»
def kindMods : List Modifier := [
  { phrase := phrase!"with the rank-nullity theorem", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 3))),
    doc := "of a ring: `rank N + rank (M / N) = rank M` for every submodule `N` of a module `M` (Mathlib `HasRankNullity`)" },
  { phrase := phrase!"of finite krull dimension", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 5))),
    doc := "of a commutative ring: the lengths of its chains of prime ideals are bounded (Mathlib `FiniteRingKrullDim`)" },
  kindNum phrase!"of krull dimension at most $v$" (.app (.constAt (C0 + 5) [P]) (.loc 1))
    "of a commutative ring: every chain of prime ideals has at most `n` strict inclusions (Mathlib `Ring.KrullDimLE n R`, `n` a natural number)",
  { phrase := phrase!"with well-founded divisibility", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 6))),
    doc := "of a commutative ring or monoid with zero: strict divisibility is well-founded (Mathlib `WfDvdMonoid`)" },
  kindAdj phrase!"virtually nilpotent" (K0 + 10) "of a group: a nilpotent subgroup has finite index (Mathlib `Group.IsVirtuallyNilpotent`)",
  kindAdj phrase!"virtually nilpotent" (K0 + 11) "of an additive group (Mathlib `AddGroup.IsVirtuallyNilpotent`)",
  kindAdj phrase!"virtually cyclic" (K0 + 12) "of an additive group (Mathlib `AddGroup.IsVirtuallyAddCyclic`)",
  { phrase := phrase!"of finite exponent", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 15))),
    doc := "of a group or a monoid: some `n > 0` has `gⁿ = 1` for all `g` (Mathlib `Monoid.ExponentExists`)" },
  { phrase := phrase!"of finite exponent", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 16))),
    doc := "of an additive group or monoid: some `n > 0` has `n • g = 0` for all `g` (Mathlib `AddMonoid.ExponentExists`)" },
  { phrase := phrase!"standard smooth", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 18) Q)),
    doc := "of a commutative algebra: it has a presentation whose Jacobian is invertible (Mathlib `Algebra.IsStandardSmooth R S`)" },
  { phrase := phrase!"standard etale", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 19) Q)),
    doc := "of a commutative algebra, also `standard étale`: of the form `(R[X]/f)_g` with `f` monic and `f′` invertible (Mathlib `Algebra.IsStandardEtale R S`)" },
  { phrase := phrase!"standard étale", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 19) Q)),
    doc := "as `standard etale`" },
  { phrase := phrase!"with going down", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 20) Q)),
    doc := "of a commutative algebra: prime ideals lie over the smaller primes of a prime below (Mathlib `Algebra.HasGoingDown R S`)" },
  { phrase := phrase!"with going up", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 21) Q)),
    doc := "of a commutative algebra: prime ideals lie over the larger primes of a prime below (Mathlib `Algebra.HasGoingUp R S`)" },
  { phrase := phrase!"geometrically reduced", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 22) Q)),
    doc := "of an algebra over a commutative ring: its base change to the algebraic closure of every residue field is reduced (Mathlib `Algebra.IsGeometricallyReduced R A`)" },
  { phrase := phrase!"of finite transcendence degree", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 23) Q)),
    doc := "of an extension of fields (Mathlib `FinTrdeg K L`)" },
  { phrase := phrase!"unramified at the infinite places", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 24) Q)),
    doc := "of an extension of number fields: no real place of the base becomes complex (Mathlib `IsUnramifiedAtInfinitePlaces K L`)" },
  { phrase := phrase!"of finite length", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 25) Q)),
    doc := "of a module: it has a finite composition series (Mathlib `IsFiniteLength R M`)" },
  { phrase := phrase!"isotypic", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 26) Q)),
    doc := "of a module: all its simple submodules are isomorphic (Mathlib `IsIsotypic R M`)" },
  { phrase := phrase!"lasker", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 27) Q)),
    doc := "of a module over a commutative ring: every submodule is a finite intersection of primary submodules (Mathlib `IsLasker R M`)" },
  { phrase := phrase!"principal", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 28) Q)),
    doc := "of a module: generated by one element (Mathlib `Module.IsPrincipal R M`)" },
  { phrase := phrase!"quasi-preprimitive", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 29) Q)),
    doc := "of a set with an action of a group: every normal subgroup acts trivially or transitively, and the action is transitive (Mathlib `MulAction.IsQuasiPreprimitive G X`)" },
  { phrase := phrase!"quasi-preprimitive", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 30) Q)),
    doc := "of a set with an action of an additive group (Mathlib `AddAction.IsQuasiPreprimitive G X`)" },
  kindRel phrase!"integrally closed in $v$" (C0 + 30) "of a commutative ring and a commutative algebra over it: every element of the algebra that is integral over the ring is in the ring (Mathlib `IsIntegrallyClosedIn R A`)"
]
-- «SegD2: nouns»
def nouns : List Noun := [
  subsetNoun phrase!"trivial block" phrase!"trivial blocks" (k1 (C0 + 24)) "of a set with an action: a subset with at most one element, or the whole set (Mathlib `MulAction.IsTrivialBlock`, `AddAction.IsTrivialBlock`)",
  subsetNoun phrase!"fixed block" phrase!"fixed blocks" (kk1 (C0 + 25)) "of a set with an action of a group: a subset `B` with `g • B = B` for all `g` (Mathlib `MulAction.IsFixedBlock G B`)",
  subsetNoun phrase!"invariant block" phrase!"invariant blocks" (kk1 (C0 + 26)) "of a set with an action of a group: a subset `B` with `g • B ⊆ B` for all `g` (Mathlib `MulAction.IsInvariantBlock G B`)",
  subsetNoun phrase!"fixed block" phrase!"fixed blocks" (kk1 (C0 + 28)) "of a set with an action of an additive monoid (Mathlib `AddAction.IsFixedBlock G B`)",
  subsetNoun phrase!"invariant block" phrase!"invariant blocks" (kk1 (C0 + 29)) "of a set with an action of an additive monoid (Mathlib `AddAction.IsInvariantBlock G B`)"
]
-- «SegD2: modifiers»
def mods : List Modifier := [
  { phrase := phrase!"conjugate to $v$ over $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun y => lamT SQ (fun _ => tt) fun _ => lamT P (fun _ => tt) fun x => app2 (lift (.constAt (C0 + 0) [P, Q])) x y,
    doc := "of two elements of an algebra over a commutative ring: they have the same minimal polynomial over the ring (Mathlib `IsConjRoot R x y`)" },
  { phrase := phrase!"strongly transcendental over $v$", prenominal := false, ty := P,
    pred := close <| lamT SQ (fun _ => tt) fun _ => lamT P (fun _ => tt) fun x => app (lift (.constAt (C0 + 1) [P, Q])) x,
    doc := "of an element of a commutative algebra (Mathlib `IsStronglyTranscendental R x`)" },
  { phrase := phrase!"almost integral over $v$", prenominal := false, ty := P,
    pred := close <| lamT SQ (fun _ => tt) fun _ => lamT P (fun _ => tt) fun x => app (lift (.constAt (C0 + 2) [P, Q])) x,
    doc := "of an element of a commutative algebra: some non-zero-divisor of the ring multiplies all its powers into the ring (Mathlib `IsAlmostIntegral R x`)" },
  elemAdj phrase!"primitive" (kk1 (C0 + 3)) "of an element of a bialgebra: its comultiplication is `a ⊗ 1 + 1 ⊗ a` (Mathlib `Bialgebra.IsPrimitiveElem R a`)",
  elemAdj phrase!"radical" (k1 (C0 + 15)) "of an element of a monoid: it divides whatever a power of it divides (Mathlib `IsRadical`)",
  { phrase := phrase!"complementary to $v$", prenominal := false, ty := SP,
    pred := close <| lamT SP (fun _ => tt) fun t => lamT SP (fun _ => tt) fun s => k2 (C0 + 16) s t,
    doc := "of two subsets of a group: every element is a product `s t` of an element of the first and one of the second in exactly one way (Mathlib `Subgroup.IsComplement S T`)" },
  { phrase := phrase!"complementary to $v$", prenominal := false, ty := SP,
    pred := close <| lamT SP (fun _ => tt) fun t => lamT SP (fun _ => tt) fun s => k2 (C0 + 17) s t,
    doc := "of two subsets of an additive group (Mathlib `AddSubgroup.IsComplement S T`)" },
  preS phrase!"semilinear" (k1 (C0 + 23)) "of a subset of a commutative additive monoid: a finite union of translates of finitely generated submonoids (Mathlib `IsSemilinearSet`)",
  { phrase := phrase!"left coset equivalent to $v$ modulo $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun b => lamT SP (fun _ => tt) fun s => lamT P (fun _ => tt) fun a => app (k2 (C0 + 19) s a) b,
    doc := "of two elements and a subset of a set with a multiplication: `a s = b s` (Mathlib `LeftCosetEquivalence s a b`)" },
  { phrase := phrase!"right coset equivalent to $v$ modulo $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun b => lamT SP (fun _ => tt) fun s => lamT P (fun _ => tt) fun a => app (k2 (C0 + 20) s a) b,
    doc := "of two elements and a subset of a set with a multiplication: `s a = s b` (Mathlib `RightCosetEquivalence s a b`)" }
]
-- «SegD2: notions»
def notions : List Notion := [
  { name := phrase!"logarithmic derivative of $v$", ty := P ⟶ P, value := .constAt (C0 + 4) [P],
    doc := "of an element of a differential field: `a′ / a` (Mathlib `Differential.logDeriv`)" },
  { name := phrase!"discriminant of $v$", ty := SP ⟶ .real, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 6),
    doc := "of a number field: the discriminant of an integral basis; `0` for a field that is no number field, as for all the numbers of a number field here (Mathlib `NumberField.discr K`)" },
  { name := phrase!"unit rank of $v$", ty := SP ⟶ .real, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 7),
    doc := "of a number field: the rank of its group of units, `r₁ + r₂ - 1` (Mathlib `NumberField.Units.rank K`)" },
  { name := phrase!"number of real places of $v$", ty := SP ⟶ .real, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 8),
    doc := "of a number field (Mathlib `NumberField.InfinitePlace.nrRealPlaces K`)" },
  { name := phrase!"number of complex places of $v$", ty := SP ⟶ .real, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 9),
    doc := "of a number field (Mathlib `NumberField.InfinitePlace.nrComplexPlaces K`)" },
  { name := phrase!"regulator of $v$", ty := SP ⟶ .real, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 10),
    doc := "of a number field (Mathlib `NumberField.Units.regulator K`)" },
  { name := phrase!"number of roots of unity of $v$", ty := SP ⟶ .real, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 11),
    doc := "of a number field: the order of the torsion subgroup of its units (Mathlib `NumberField.Units.torsionOrder K`)" },
  { name := phrase!"class number of $v$", ty := SP ⟶ .real, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 13),
    doc := "of a number field: the number of ideal classes of its ring of integers (Mathlib `NumberField.classNumber K`)" },
  { name := phrase!"house of $v$", ty := P ⟶ .real, value := .constAt (C0 + 12) [P],
    doc := "of an element of a number field: the largest absolute value of its conjugates (Mathlib `NumberField.house`)" },
  { name := phrase!"nilpotency index of $v$", ty := P ⟶ .real, value := .constAt (C0 + 14) [P],
    doc := "of an element of a ring or a monoid with zero: the least `k` with `xᵏ = 0`, `0` where there is none (Mathlib `nilpotencyClass`)" },
  { name := phrase!"double coset of $v$ by $v$ and $v$", ty := P ⟶ SP ⟶ SP ⟶ SP, value := .constAt (C0 + 18) [P],
    doc := "of an element and two subsets of a group: the products `h a k` (Mathlib `DoubleCoset.doubleCoset a H K`)" },
  { name := phrase!"commuting probability of $v$", ty := SP ⟶ .real, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 21),
    doc := "of a finite group or set with a multiplication: the share of the pairs that commute (Mathlib `commProb`)" },
  { name := phrase!"free rank of $v$", ty := SP ⟶ .real, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 22),
    doc := "of a finitely generated abelian group: the rank of its quotient by the torsion subgroup, `0` where the group is not finitely generated (Mathlib `CommGroup.freeRank`)" },
  { name := phrase!"set of fixed points of $v$", ty := SP ⟶ SP, value := close <| lamT SP (fun _ => tt) fun _ => kk (C0 + 27),
    doc := "of a set with an action of an additive monoid: the elements that every element fixes (Mathlib `AddAction.fixedPoints G X`)" }
]
-- «SegD2: notations»
def methods : List Method := []
end SegD2
#guard SegD2.K0 == SegC2.K0 + SegC2.classes.length
#guard SegD2.C0 == SegC2.C0 + SegC2.table.length

namespace SegE2
/-- The number of the first class of the segment, and of its first constant. -/
def K0 : Nat := 561
def C0 : Nat := 525
-- «SegE2: classes»
def classes : List TyCon := [
  { name := w!"stably finite", lean := w!"IsStablyFiniteRing", needs := [10], prop := true }]            -- K0 + 0
-- «SegE2: constants» `(type, TeX name, Lean name, the classes it needs)`
def table : List (Ty × Codes × Codes × List Ty) := [
  -- (simple graphs on a type of the article)
  (GR ⟶ SP, w!"\\operatorname{supp}", w!"Leanify.Types.graphSupportOf", []),                              -- C0 + 0
  (P ⟶ P ⟶ GR, w!"\\operatorname{edge}", w!"Leanify.Types.edgeGraphOf", []),                             -- C0 + 1
  (GR, w!"\\overline{K}", w!"Leanify.Types.emptyGraphOf", []),                                             -- C0 + 2
  (GR, w!"\\operatorname{Hasse}", w!"Leanify.Types.hasseOf", [cls 32]),                                    -- C0 + 3
  (SP ⟶ GR, w!"\\operatorname{Cay}", w!"Leanify.Types.mulCayleyOf", [cls 0]),                             -- C0 + 4
  (SP ⟶ GR, w!"\\operatorname{Cay}^{+}", w!"Leanify.Types.addCayleyOf", [cls 6]),                         -- C0 + 5
  (SP ⟶ GR, w!"\\operatorname{Circ}", w!"Leanify.Types.circulantGraphOf", [cls 168]),                     -- C0 + 6
  (cls 181 Q ⟶ MAT, w!"L", w!"Leanify.Types.lapMatrixOf", [cls 10, cls 182 Q, cls 183 Q]),                -- C0 + 7
  (cls 181 Q ⟶ MAT, w!"D", w!"Leanify.Types.degMatrixOf", [cls 10, cls 182 Q, cls 183 Q]),                -- C0 + 8
  (GR ⟶ SP ⟶ SP ⟶ .prop, w!"\\operatorname{CompleteBetween}", w!"Leanify.Types.IsCompleteBetweenOf", []), -- C0 + 9
  (GR ⟶ SP ⟶ SP ⟶ GR, w!"\\operatorname{between}", w!"Leanify.Types.betweenOf", []),                     -- C0 + 10
  (GR ⟶ P ⟶ GR, w!"\\operatorname{del}", w!"Leanify.Types.deleteIncidenceSetOf", []),                    -- C0 + 11
  (GR ⟶ .prop, w!"\\operatorname{LocallyLinear}", w!"Leanify.Types.LocallyLinearOf", []),                 -- C0 + 12
  (GR ⟶ .prop, w!"\\operatorname{EdgeDisjointTriangles}", w!"Leanify.Types.EdgeDisjointTrianglesOf", []), -- C0 + 13
  (GR ⟶ .real ⟶ .prop, w!"\\operatorname{EdgeConnected}", w!"Leanify.Types.IsEdgeConnectedOf", []),      -- C0 + 14
  (GR ⟶ .real ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{EdgeReachable}", w!"Leanify.Types.IsEdgeReachableOf", []), -- C0 + 15
  (GR ⟶ SP, w!"\\operatorname{UV}", w!"Leanify.Types.universalVertsOf", []),                              -- C0 + 16
  (GR ⟶ SP, w!"\\operatorname{center}", w!"Leanify.Types.graphCenterOf", []),                             -- C0 + 17
  (PQ ⟶ cls 181 Q ⟶ GR, w!"\\operatorname{comap}", w!"Leanify.Types.comapGraphOf", []),                  -- C0 + 18
  -- (square matrices over a ring, indexed by a finite index set)
  (MAT ⟶ .prop, w!"\\operatorname{AdjMatrix}", w!"Leanify.Types.IsAdjMatrixOf", [cls 10]),                -- C0 + 19
  (MAT ⟶ MAT, w!"\\operatorname{compl}", w!"Leanify.Types.complMatOf", [cls 10]),                         -- C0 + 20
  (MAT ⟶ POL, w!"\\chi^{\\mathrm{rev}}", w!"Leanify.Types.charpolyRevOf", [cls 11, cls 182 Q, cls 183 Q]), -- C0 + 21
  (MAT ⟶ P, w!"\\operatorname{disc}", w!"Leanify.Types.discrMatOf", [cls 11, cls 182 Q, cls 183 Q]),      -- C0 + 22
  (MAT ⟶ .prop, w!"\\operatorname{Hadamard}", w!"Leanify.Types.IsHadamardMat", [cls 10, cls 93, cls 182 Q, cls 183 Q]), -- C0 + 23
  (MAT ⟶ .prop, w!"\\operatorname{TU}", w!"Leanify.Types.IsTotallyUnimodularMat", [cls 11]),              -- C0 + 24
  (MAT ⟶ .prop, w!"\\operatorname{Irreducible}", w!"Leanify.Types.IsIrreducibleMat", [cls 10, cls 34]),   -- C0 + 25
  (MAT ⟶ .prop, w!"\\operatorname{Primitive}", w!"Leanify.Types.IsPrimitiveMat", [cls 10, cls 34, cls 182 Q, cls 183 Q]), -- C0 + 26
  (MAT ⟶ .prop, w!"\\operatorname{OrthRows}", w!"Leanify.Types.HasOrthogonalRowsMat", [cls 10, cls 182 Q]), -- C0 + 27
  (MAT ⟶ .prop, w!"\\operatorname{OrthCols}", w!"Leanify.Types.HasOrthogonalColsMat", [cls 10, cls 182 Q]), -- C0 + 28
  (Q ⟶ Q ⟶ MAT, w!"\\operatorname{swap}", w!"Leanify.Types.swapMatOf", [cls 10, cls 183 Q]),             -- C0 + 29
  (P ⟶ Q ⟶ Q ⟶ MAT, w!"T_{#2#3}(#1)", w!"Leanify.Types.transvectionOf", [cls 11, cls 183 Q]),           -- C0 + 30
  -- (polynomials over a ring)
  (POL ⟶ POL, w!"\\operatorname{eraseLead}", w!"Leanify.Types.eraseLeadOf", [cls 10]),                    -- C0 + 31
  (POL ⟶ POL, w!"\\operatorname{divX}", w!"Leanify.Types.divXOf", [cls 10]),                              -- C0 + 32
  (POL ⟶ .real ⟶ POL, w!"\\operatorname{erase}", w!"Leanify.Types.erasePolyOf", [cls 10]),               -- C0 + 33
  (POL ⟶ .real ⟶ P ⟶ POL, w!"\\operatorname{update}", w!"Leanify.Types.updatePolyOf", [cls 10]),        -- C0 + 34
  (POL ⟶ .real ⟶ POL, w!"\\operatorname{reflect}", w!"Leanify.Types.reflectPolyOf", [cls 10]),           -- C0 + 35
  (POL ⟶ .real ⟶ POL, w!"\\operatorname{contract}", w!"Leanify.Types.contractPolyOf", [cls 11]),         -- C0 + 36
  (POL ⟶ .prop, w!"\\operatorname{TrailingMonic}", w!"Leanify.Types.IsTrailingMonicPoly", [cls 10]),      -- C0 + 37
  (POL ⟶ P, w!"\\operatorname{nextCoeffUp}", w!"Leanify.Types.nextCoeffUpOf", [cls 10]),                  -- C0 + 38
  (POL ⟶ POL ⟶ POL, w!"\\operatorname{cancelLeads}", w!"Leanify.Types.cancelLeadsOf", [cls 10]),         -- C0 + 39
  (POL ⟶ P, w!"\\operatorname{disc}", w!"Leanify.Types.discrPolyOf", [cls 11]),                           -- C0 + 40
  (cls 180 Q ⟶ SP, w!"\\operatorname{rootSet}", w!"Leanify.Types.rootSetOf", [cls 11 Q, cls 12, clsOver 37 Q]), -- C0 + 41
  (P ⟶ cls 180 Q, w!"\\operatorname{ann}", w!"Leanify.Types.annIdealGeneratorOf", [cls 12 Q, cls 10, clsOver 37 Q]), -- C0 + 42
  (POL ⟶ POL, w!"\\operatorname{factor}", w!"Leanify.Types.factorPolyOf", [cls 12]),                      -- C0 + 43
  (.real ⟶ P ⟶ SP, w!"\\operatorname{nthRoots}", w!"Leanify.Types.nthRootsSetOf", [cls 12]),            -- C0 + 44
  (POL ⟶ SP, w!"\\operatorname{coeffs}", w!"Leanify.Types.coeffsSetOf", [cls 10]),                        -- C0 + 45
  (POL ⟶ .real, w!"\\operatorname{supNorm}", w!"Leanify.Types.supNormPolyOf", [cls 199]),                 -- C0 + 46
  (.real ⟶ .real ⟶ POL, w!"\\operatorname{bernstein}", w!"Leanify.Types.bernsteinOf", [cls 11]),         -- C0 + 47
  (.real ⟶ POL, w!"\\operatorname{C}", w!"Leanify.Types.vietaLucasOf", [cls 11]),                         -- C0 + 48
  (.real ⟶ POL, w!"\\operatorname{S}", w!"Leanify.Types.vietaFibonacciOf", [cls 11]),                     -- C0 + 49
  (POL ⟶ POL ⟶ POL, w!"\\operatorname{quo}", w!"Leanify.Types.fieldDivPolyOf", [cls 12]),                -- C0 + 50
  (POL ⟶ POL ⟶ POL, w!"\\operatorname{rem}", w!"Leanify.Types.fieldModPolyOf", [cls 12]),               -- C0 + 51
  (MAT ⟶ .prop, w!"\\operatorname{SeparatingLeft}", w!"Leanify.Types.SeparatingLeftMat", [cls 10, cls 182 Q]), -- C0 + 52
  (MAT ⟶ .prop, w!"\\operatorname{SeparatingRight}", w!"Leanify.Types.SeparatingRightMat", [cls 10, cls 182 Q]), -- C0 + 53
  (.real ⟶ .real ⟶ P ⟶ POL, w!"\\operatorname{dickson}", w!"Leanify.Types.dicksonOf", [cls 11])]         -- C0 + 54
-- «SegE2: nouns of types»
def kinds : List Noun := []
-- «SegE2: modifiers of nouns of types»
def kindMods : List Modifier := [
  kindAdj phrase!"stably finite" (K0 + 0) "of a ring: in every ring of square matrices over it, a one-sided inverse is two-sided (Mathlib `IsStablyFiniteRing`)"]
-- «SegE2: nouns»
def nouns : List Noun := [
  { sing := phrase!"adjacency matrix", plural := phrase!"adjacency matrices", ty := MAT,
    pred := close (lamT MAT (fun _ => tt) fun a => app (lift (.constAt (C0 + 19) [P, Q])) a),
    doc := "of a square matrix: symmetric, with entries `0` and `1` and zeros on the diagonal (Mathlib `Matrix.IsAdjMatrix`)" }]
-- «SegE2: modifiers»
def mods : List Modifier := [
  { phrase := phrase!"complete between $v$ and $v$", prenominal := false, ty := GR,
    pred := close <| lamT SP (fun _ => tt) fun a => lamT SP (fun _ => tt) fun b => lamT GR (fun _ => tt) fun g => app2 (k1 (C0 + 9) g) a b,
    doc := "of a simple graph and two sets of vertices: every vertex of the one is adjacent to every vertex of the other (Mathlib `SimpleGraph.IsCompleteBetween`)" },
  { phrase := phrase!"locally linear", prenominal := true, ty := GR,
    pred := close <| lamT GR (fun _ => tt) (k1 (C0 + 12)),
    doc := "of a simple graph: every edge is in exactly one triangle (Mathlib `SimpleGraph.LocallyLinear`)" },
  { phrase := phrase!"with edge-disjoint triangles", prenominal := false, ty := GR,
    pred := close <| lamT GR (fun _ => tt) (k1 (C0 + 13)),
    doc := "of a simple graph: any two triangles share at most one vertex (Mathlib `SimpleGraph.EdgeDisjointTriangles`)" },
  { phrase := phrase!"$v$-edge-connected", prenominal := true, ty := GR,
    pred := close <| lamT .real (fun _ => tt) fun n => lamT GR (fun _ => tt) fun g => k2 (C0 + 14) g n,
    doc := "of a simple graph, for a natural number `k`: any two vertices stay reachable after removing fewer than `k` edges (Mathlib `SimpleGraph.IsEdgeConnected`)" },
  { phrase := phrase!"$v$-edge-reachable from $v$ in $v$", prenominal := false, ty := P,
    pred := close <| lamT .real (fun _ => tt) fun n => lamT P (fun _ => tt) fun v => lamT GR (fun _ => tt) fun g => lamT P (fun _ => tt) fun u => app2 (k2 (C0 + 15) g n) u v,
    doc := "of two vertices of a simple graph, for a natural number `k`: they stay reachable from each other after removing fewer than `k` edges (Mathlib `SimpleGraph.IsEdgeReachable`)" },
  { phrase := phrase!"Hadamard", prenominal := true, ty := MAT,
    pred := close <| lamT MAT (fun _ => tt) (fun a => app (lift (.constAt (C0 + 23) [P, Q])) a),
    doc := "of a square matrix over a star ring: its entries are unitary and `A A^* = A^* A = n` (Mathlib `Matrix.IsHadamard`)" },
  { phrase := phrase!"totally unimodular", prenominal := true, ty := MAT,
    pred := close <| lamT MAT (fun _ => tt) (fun a => app (lift (.constAt (C0 + 24) [P, Q])) a),
    doc := "of a matrix over a commutative ring: every square submatrix has determinant `0`, `1` or `-1` (Mathlib `Matrix.IsTotallyUnimodular`)" },
  { phrase := phrase!"irreducible", prenominal := true, ty := MAT,
    pred := close <| lamT MAT (fun _ => tt) (fun a => app (lift (.constAt (C0 + 25) [P, Q])) a),
    doc := "of a square matrix over a linearly ordered ring: its entries are nonnegative and the directed graph of its positive entries is strongly connected (Mathlib `Matrix.IsIrreducible`)" },
  { phrase := phrase!"primitive", prenominal := true, ty := MAT,
    pred := close <| lamT MAT (fun _ => tt) (fun a => app (lift (.constAt (C0 + 26) [P, Q])) a),
    doc := "of a square matrix over a linearly ordered ring: its entries are nonnegative and some power of it has only positive entries (Mathlib `Matrix.IsPrimitive`)" },
  { phrase := phrase!"with orthogonal rows", prenominal := false, ty := MAT,
    pred := close <| lamT MAT (fun _ => tt) (fun a => app (lift (.constAt (C0 + 27) [P, Q])) a),
    doc := "of a square matrix: the dot product of any two distinct rows is `0` (Mathlib `Matrix.HasOrthogonalRows`)" },
  { phrase := phrase!"with orthogonal columns", prenominal := false, ty := MAT,
    pred := close <| lamT MAT (fun _ => tt) (fun a => app (lift (.constAt (C0 + 28) [P, Q])) a),
    doc := "of a square matrix: the dot product of any two distinct columns is `0` (Mathlib `Matrix.HasOrthogonalCols`)" },
  { phrase := phrase!"left-separating", prenominal := true, ty := MAT,
    pred := close <| lamT MAT (fun _ => tt) (fun a => app (lift (.constAt (C0 + 52) [P, Q])) a),
    doc := "of a square matrix: only the zero vector `v` has `v A w = 0` for all `w` (Mathlib `Matrix.SeparatingLeft`)" },
  { phrase := phrase!"right-separating", prenominal := true, ty := MAT,
    pred := close <| lamT MAT (fun _ => tt) (fun a => app (lift (.constAt (C0 + 53) [P, Q])) a),
    doc := "of a square matrix: only the zero vector `w` has `v A w = 0` for all `v` (Mathlib `Matrix.SeparatingRight`)" },
  { phrase := phrase!"trailing monic", prenominal := true, ty := POL,
    pred := close <| lamT POL (fun _ => tt) (k1 (C0 + 37)),
    doc := "of a polynomial: its trailing coefficient is `1` (Mathlib `Polynomial.TrailingMonic`)" }]
-- «SegE2: notions»
def notions : List Notion := [
  { name := phrase!"support of $v$", ty := GR ⟶ SP,
    value := .constAt (C0 + 0) [P],
    doc := "of a simple graph: the vertices with a neighbour (Mathlib `SimpleGraph.support`)" },
  { name := phrase!"graph with the single edge from $v$ to $v$", ty := P ⟶ P ⟶ GR,
    value := .constAt (C0 + 1) [P],
    doc := "the simple graph with one edge, between the two vertices, and none where they are equal (Mathlib `SimpleGraph.edge`)" },
  { name := phrase!"empty graph on $v$", ty := SP ⟶ GR,
    value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 2),
    doc := "on a type: no two vertices are adjacent (Mathlib `SimpleGraph.emptyGraph V`, `⊥`)" },
  { name := phrase!"Hasse diagram of $v$", ty := SP ⟶ GR,
    value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 3),
    doc := "of an ordered set: two elements are adjacent where one covers the other (Mathlib `SimpleGraph.hasse`)" },
  { name := phrase!"Cayley graph of $v$", ty := SP ⟶ GR,
    value := .constAt (C0 + 4) [P],
    doc := "of a set of generators in a set with a multiplication: `u` and `v` are adjacent where `u g = v` or `v g = u` for a generator `g` (Mathlib `SimpleGraph.mulCayley`)" },
  { name := phrase!"additive Cayley graph of $v$", ty := SP ⟶ GR,
    value := .constAt (C0 + 5) [P],
    doc := "the same for an addition (Mathlib `SimpleGraph.addCayley`)" },
  { name := phrase!"circulant graph of $v$", ty := SP ⟶ GR,
    value := .constAt (C0 + 6) [P],
    doc := "of a set of jumps in an additive group: `u` and `v` are adjacent where `u - v` or `v - u` is a jump (Mathlib `SimpleGraph.circulantGraph`)" },
  { name := phrase!"Laplacian matrix of $v$ over $v$", ty := cls 181 Q ⟶ SP ⟶ MAT,
    value := close <| lamT (cls 181 Q) (fun _ => tt) fun g => lamT SP (fun _ => tt) fun _ => app (lift (.constAt (C0 + 7) [P, Q])) g,
    doc := "of a simple graph on a finite index set, over a ring: the degree matrix minus the adjacency matrix (Mathlib `SimpleGraph.lapMatrix`)" },
  { name := phrase!"degree matrix of $v$ over $v$", ty := cls 181 Q ⟶ SP ⟶ MAT,
    value := close <| lamT (cls 181 Q) (fun _ => tt) fun g => lamT SP (fun _ => tt) fun _ => app (lift (.constAt (C0 + 8) [P, Q])) g,
    doc := "of a simple graph on a finite index set, over a ring: the diagonal matrix of the degrees of the vertices (Mathlib `SimpleGraph.degMatrix`)" },
  { name := phrase!"subgraph of $v$ between $v$ and $v$", ty := GR ⟶ SP ⟶ SP ⟶ GR,
    value := .constAt (C0 + 10) [P],
    doc := "of a simple graph and two sets of vertices: the graph of its edges with one end in each set (Mathlib `SimpleGraph.between`)" },
  { name := phrase!"graph obtained from $v$ by deleting the edges at $v$", ty := GR ⟶ P ⟶ GR,
    value := .constAt (C0 + 11) [P],
    doc := "of a simple graph and a vertex (Mathlib `SimpleGraph.deleteIncidenceSet`)" },
  { name := phrase!"set of universal vertices of $v$", ty := GR ⟶ SP,
    value := .constAt (C0 + 16) [P],
    doc := "of a simple graph: the vertices adjacent to every other vertex (Mathlib `SimpleGraph.universalVerts`)" },
  { name := phrase!"center of $v$", ty := GR ⟶ SP,
    value := .constAt (C0 + 17) [P],
    doc := "of a simple graph: the vertices whose eccentricity is the radius (Mathlib `SimpleGraph.center`)" },
  { name := phrase!"pullback of $v$ along $v$", ty := cls 181 Q ⟶ PQ ⟶ GR,
    value := close <| lamT (cls 181 Q) (fun _ => tt) fun g => lamT PQ (fun _ => tt) fun f => app2 (lift (.constAt (C0 + 18) [P, Q])) f g,
    doc := "of a simple graph along a map into its vertices: `u` and `v` are adjacent where `f(u)` and `f(v)` are (Mathlib `SimpleGraph.comap`)" },
  { name := phrase!"complement of $v$", ty := MAT ⟶ MAT,
    value := .constAt (C0 + 20) [P, Q],
    doc := "of a square matrix of zeros and ones: `1` off the diagonal where the matrix has `0`, and `0` elsewhere (Mathlib `Matrix.compl`)" },
  { name := phrase!"reverse characteristic polynomial of $v$", ty := MAT ⟶ POL,
    value := .constAt (C0 + 21) [P, Q],
    doc := "of a square matrix over a commutative ring: `det(1 - X A)`, the reverse of the characteristic polynomial (Mathlib `Matrix.charpolyRev`)" },
  { name := phrase!"discriminant of $v$", ty := MAT ⟶ P,
    value := .constAt (C0 + 22) [P, Q],
    doc := "of a square matrix over a commutative ring: the discriminant of its characteristic polynomial (Mathlib `Matrix.discr`)" },
  { name := phrase!"swap matrix of $v$ and $v$ over $v$", ty := Q ⟶ Q ⟶ SP ⟶ MAT,
    value := close <| lamT Q (fun _ => tt) fun i => lamT Q (fun _ => tt) fun j => lamT SP (fun _ => tt) fun _ => app2 (lift (.constAt (C0 + 29) [P, Q])) i j,
    doc := "the identity matrix with the two rows exchanged (Mathlib `Matrix.swap R i j`)" },
  { name := phrase!"transvection matrix with $v$ in row $v$ and column $v$", ty := P ⟶ Q ⟶ Q ⟶ MAT,
    value := .constAt (C0 + 30) [P, Q],
    doc := "the identity matrix plus the single-entry matrix (Mathlib `Matrix.transvection i j c`)" },
  { name := phrase!"polynomial obtained from $v$ by erasing its leading term", ty := POL ⟶ POL,
    value := .constAt (C0 + 31) [P],
    doc := "(Mathlib `Polynomial.eraseLead`)" },
  { name := phrase!"quotient of $v$ by the indeterminate", ty := POL ⟶ POL,
    value := .constAt (C0 + 32) [P],
    doc := "of a polynomial: its coefficients shifted down by one degree, the constant coefficient dropped (Mathlib `Polynomial.divX`)" },
  { name := phrase!"polynomial obtained from $v$ by erasing the coefficient of degree $v$", ty := POL ⟶ .real ⟶ POL,
    value := .constAt (C0 + 33) [P],
    doc := "(Mathlib `Polynomial.erase n f`)" },
  { name := phrase!"polynomial obtained from $v$ by replacing the coefficient of degree $v$ with $v$", ty := POL ⟶ .real ⟶ P ⟶ POL,
    value := .constAt (C0 + 34) [P],
    doc := "(Mathlib `Polynomial.update f n a`)" },
  { name := phrase!"reflection of $v$ about degree $v$", ty := POL ⟶ .real ⟶ POL,
    value := .constAt (C0 + 35) [P],
    doc := "of a polynomial and a natural number `N`: the coefficient of degree `i ≤ N` moves to degree `N - i` (Mathlib `Polynomial.reflect N f`)" },
  { name := phrase!"contraction of $v$ by $v$", ty := POL ⟶ .real ⟶ POL,
    value := .constAt (C0 + 36) [P],
    doc := "of a polynomial and a natural number `p`: the polynomial whose coefficient of degree `n` is that of degree `n p` (Mathlib `Polynomial.contract p f`)" },
  { name := phrase!"second lowest coefficient of $v$", ty := POL ⟶ P,
    value := .constAt (C0 + 38) [P],
    doc := "of a polynomial: the coefficient one degree above the trailing one, `0` for a constant (Mathlib `Polynomial.nextCoeffUp`)" },
  { name := phrase!"cancellation of the leading terms of $v$ and $v$", ty := POL ⟶ POL ⟶ POL,
    value := .constAt (C0 + 39) [P],
    doc := "of two polynomials: both multiplied by monomials to the same leading term, then subtracted (Mathlib `Polynomial.cancelLeads`)" },
  { name := phrase!"discriminant of $v$", ty := POL ⟶ P,
    value := .constAt (C0 + 40) [P],
    doc := "of a polynomial over a commutative ring (Mathlib `Polynomial.discr`)" },
  { name := phrase!"set of roots of $v$ in $v$", ty := cls 180 Q ⟶ SP ⟶ SP,
    value := close <| lamT (cls 180 Q) (fun _ => tt) fun f => lamT SP (fun _ => tt) fun _ => app (lift (.constAt (C0 + 41) [P, Q])) f,
    doc := "of a polynomial over a commutative ring, in a field that is an algebra over it (Mathlib `Polynomial.rootSet f L`)" },
  { name := phrase!"monic generator of the annihilating ideal of $v$ over $v$", ty := P ⟶ SQ ⟶ cls 180 Q,
    value := close <| lamT P (fun _ => tt) fun a => lamT SQ (fun _ => tt) fun _ => app (lift (.constAt (C0 + 42) [P, Q])) a,
    doc := "of an element of an algebra over a field: the monic generator of the ideal of the polynomials that vanish at it (Mathlib `Polynomial.annIdealGenerator`)" },
  { name := phrase!"distinguished irreducible factor of $v$", ty := POL ⟶ POL,
    value := .constAt (C0 + 43) [P],
    doc := "of a polynomial over a field: an irreducible factor of it, chosen once, `X` where it has none (Mathlib `Polynomial.factor`)" },
  { name := phrase!"set of $v$th roots of $v$", ty := .real ⟶ P ⟶ SP,
    value := .constAt (C0 + 44) [P],
    doc := "of an element of a field: the `x` with `x^n = a` (Mathlib `Polynomial.nthRootsFinset n a`, as a set)" },
  { name := phrase!"set of coefficients of $v$", ty := POL ⟶ SP,
    value := .constAt (C0 + 45) [P],
    doc := "of a polynomial: its nonzero coefficients (Mathlib `Polynomial.coeffs`, as a set)" },
  { name := phrase!"supremum norm of $v$", ty := POL ⟶ .real,
    value := .constAt (C0 + 46) [P],
    doc := "of a polynomial over a seminormed ring: the largest norm of a coefficient, its naive height (Mathlib `Polynomial.supNorm`)" },
  { name := phrase!"Bernstein polynomial of degree $v$ and index $v$ over $v$", ty := .real ⟶ .real ⟶ SP ⟶ POL,
    value := close <| lamT .real (fun _ => tt) fun n => lamT .real (fun _ => tt) fun m => lamT SP (fun _ => tt) fun _ => k2 (C0 + 47) n m,
    doc := "`\\binom{n}{k} X^k (1 - X)^{n-k}` over a commutative ring (Mathlib `bernsteinPolynomial R n k`)" },
  { name := phrase!"$v$th rescaled Chebyshev polynomial of the first kind over $v$", ty := .real ⟶ SP ⟶ POL,
    value := close <| lamT .real (fun _ => tt) fun n => lamT SP (fun _ => tt) fun _ => k1 (C0 + 48) n,
    doc := "the Vieta-Lucas polynomial `C_n`, with `C_n(2x) = 2 T_n(x)`, for an integer `n` (Mathlib `Polynomial.Chebyshev.C R n`)" },
  { name := phrase!"$v$th rescaled Chebyshev polynomial of the second kind over $v$", ty := .real ⟶ SP ⟶ POL,
    value := close <| lamT .real (fun _ => tt) fun n => lamT SP (fun _ => tt) fun _ => k1 (C0 + 49) n,
    doc := "the Vieta-Fibonacci polynomial `S_n`, with `S_n(2x) = U_n(x)`, for an integer `n` (Mathlib `Polynomial.Chebyshev.S R n`)" },
  { name := phrase!"$v$th Dickson polynomial of kind $v$ with parameter $v$", ty := .real ⟶ .real ⟶ P ⟶ POL,
    value := .constAt (C0 + 54) [P],
    doc := "over a commutative ring, for natural numbers `n` and `k` (Mathlib `Polynomial.dickson k a n`)" },
  { name := phrase!"Euclidean quotient of $v$ by $v$", ty := POL ⟶ POL ⟶ POL,
    value := .constAt (C0 + 50) [P],
    doc := "of two polynomials over a field (Mathlib `f / g`, `Polynomial.div`)" },
  { name := phrase!"Euclidean remainder of $v$ by $v$", ty := POL ⟶ POL ⟶ POL,
    value := .constAt (C0 + 51) [P],
    doc := "of two polynomials over a field (Mathlib `f % g`, `Polynomial.mod`)" }]
-- «SegE2: notations»
def methods : List Method := []
end SegE2
#guard SegE2.K0 == SegD2.K0 + SegD2.classes.length
#guard SegE2.C0 == SegD2.C0 + SegD2.table.length

/-! ### Round 3 (segments A to F, closed) -/

namespace SegA3
/-- The number of the first class of the segment, and of its first constant. -/
def K0 : Nat := 562
def C0 : Nat := 580
-- «SegA3: classes»
def classes : List TyCon := [
  { name := w!"regular cardinal order", lean := w!"IsRegularCardinalOrder", needs := [34, 141], prop := true }]  -- K0 + 0
-- «SegA3: constants» `(type, TeX name, Lean name, the classes it needs)`
def table : List (Ty × Codes × Codes × List Ty) := [
  (PQ ⟶ .prop, w!"\\operatorname{IsConst}", w!"Leanify.Types.IsConstMap", []),  -- C0 + 0
  (PQ ⟶ .prop, w!"\\operatorname{FiniteToOne}", w!"Leanify.Types.IsFiniteToOneOf", []),  -- C0 + 1
  (PQ ⟶ .prop, w!"\\operatorname{Northcott}", w!"Leanify.Types.IsNorthcottOf", [cls 30 Q]),  -- C0 + 2
  (PQ ⟶ (Q ⟶ P) ⟶ SQ ⟶ .prop, w!"\\operatorname{LeftInvOn}", w!"Leanify.Types.LeftInvOnOf", []),  -- C0 + 3
  (PQ ⟶ (Q ⟶ P) ⟶ SP ⟶ .prop, w!"\\operatorname{RightInvOn}", w!"Leanify.Types.RightInvOnOf", []),  -- C0 + 4
  (PQ ⟶ (Q ⟶ P) ⟶ SQ ⟶ SP ⟶ .prop, w!"\\operatorname{InvOn}", w!"Leanify.Types.InvOnOf", []),  -- C0 + 5
  (PQ ⟶ SP ⟶ SQ, w!"\\operatorname{kernImage}", w!"Leanify.Types.kernImageOf", []),  -- C0 + 6
  (PQ ⟶ SP ⟶ P ⟶ .prop, w!"\\operatorname{IsExtrOn}", w!"Leanify.Types.IsExtrOnOf", [cls 32 Q]),  -- C0 + 7
  (RP ⟶ RP, w!"\\operatorname{Join}", w!"Relation.Join", []),  -- C0 + 8
  (SP ⟶ SP ⟶ .prop, w!"\\operatorname{SuperChain}", w!"Leanify.Types.IsSuperChainLE", [cls 30]),  -- C0 + 9
  (SP ⟶ SP, w!"\\operatorname{SuccChain}", w!"Leanify.Types.succChainLE", [cls 30]),  -- C0 + 10
  (SP, w!"\\operatorname{maxChain}", w!"Leanify.Types.maxChainLE", [cls 30]),  -- C0 + 11
  (SP ⟶ .prop, w!"\\operatorname{ChainClosure}", w!"Leanify.Types.ChainClosureLE", [cls 30]),  -- C0 + 12
  (SP ⟶ SP ⟶ SP, w!"#1\\barwedge #2", w!"Leanify.Types.infsOf", [cls 81]),  -- C0 + 13
  (SP ⟶ SP ⟶ SP, w!"#1\\veebar #2", w!"Leanify.Types.supsOf", [cls 81]),  -- C0 + 14
  (P ⟶ .real, w!"\\operatorname{encode}", w!"Leanify.Types.encodeOf", [cls (SegA2.K0 + 1)]),  -- C0 + 15
  (.real ⟶ P, w!"\\operatorname{ofNat}", w!"Leanify.Types.ofNatOf", [cls (SegA2.K0 + 2)]),  -- C0 + 16
  (P, w!"\\operatorname{rad}", w!"Leanify.Types.orderRadicalOf", [cls 83]),  -- C0 + 17
  (P ⟶ P ⟶ .prop, w!"\\operatorname{IsMaximal}", w!"Leanify.Types.IsMaximalJHOf", [cls 81, cls (SegA2.K0 + 8)]),  -- C0 + 18
  (.real ⟶ SP ⟶ SP ⟶ .prop, w!"\\operatorname{CovBySMul}", w!"Leanify.Types.IsCovBySMulOf", [cls 3]),  -- C0 + 19
  (.real ⟶ SP ⟶ SP ⟶ .prop, w!"\\operatorname{CovByVAdd}", w!"Leanify.Types.IsCovByVAddOf", [cls 167]),  -- C0 + 20
  (.real ⟶ SP ⟶ .prop, w!"\\operatorname{ApproxSubgroup}", w!"Leanify.Types.IsApproximateSubgroupOf", [cls 4]),  -- C0 + 21
  (.real, w!"\\operatorname{RS}", w!"Leanify.Types.ruzsaSzemerediNumberOf", [cls 182, cls 183]),  -- C0 + 22
  (P ⟶ P ⟶ P ⟶ P, w!"\\operatorname{compress}", w!"Leanify.Types.uvCompressOf", [cls 219]),  -- C0 + 23
  (P ⟶ P ⟶ P ⟶ P, w!"\\operatorname{swap}", w!"Leanify.Types.swapOf", []),  -- C0 + 24
  (SP ⟶ PQ ⟶ PQ ⟶ PQ, w!"\\operatorname{piecewise}", w!"Leanify.Types.piecewiseOf", []),  -- C0 + 25
  (SP ⟶ .prop, w!"\\operatorname{BooleanGenerators}", w!"Leanify.Types.IsBooleanGeneratorsOf", [cls 83]),  -- C0 + 26
  (PQ ⟶ PQ ⟶ Q ⟶ Q ⟶ .prop, w!"\\operatorname{CoeqRel}", w!"Leanify.Types.coequalizerRelOf", []),  -- C0 + 27
  (SP ⟶ SEQ ⟶ .prop, w!"\\operatorname{BadSeq}", w!"Leanify.Types.IsBadSeqLE", [cls 30])]  -- C0 + 28
-- «SegA3: nouns of types»
def kinds : List Noun := [
  kind phrase!"regular cardinal order" phrase!"regular cardinal orders" [34, 141, K0 + 0] "a well-founded totally ordered set whose order type is at most the ordinal of its cofinality: a regular cardinal (Mathlib `IsRegularCardinalOrder`)"]
-- «SegA3: modifiers of nouns of types»
def kindMods : List Modifier := []
-- «SegA3: nouns»
def nouns : List Noun := [
  relNoun phrase!"superchain" phrase!"superchains" (fun a h => k2 (C0 + 9) a h) "of a subset of an ordered set: a chain that contains it properly (Mathlib `SuperChain (· ≤ ·)`)",
  subsetNoun phrase!"set of boolean generators" phrase!"sets of boolean generators" (k1 (C0 + 26)) "of a complete lattice: atoms such that a compact element below the supremum of finitely many of them is the supremum of some of these (Mathlib `IsCompactlyGenerated.BooleanGenerators`)"]
-- «SegA3: modifiers»
def mods : List Modifier := [
  mapAdj phrase!"constant" (kk1 (C0 + 0)) "of a map: any two points have the same value (Mathlib `Function.IsConst`)",
  mapAdj phrase!"finite-to-one" (kk1 (C0 + 1)) "of a map: the preimage of a finite set is finite, the cofinite filter tends to the cofinite filter (Mathlib `Filter.TendstoCofinite`)",
  mapAdj phrase!"northcott" (kk1 (C0 + 2)) "of a map to an ordered set: the points whose value is at most `b` are finitely many, for every `b` (Mathlib `Northcott`)",
  { phrase := phrase!"left inverse to $v$ on $v$", prenominal := false, ty := PQ,
    pred := close <| lamT (Q ⟶ P) (fun _ => tt) fun f => lamT SQ (fun _ => tt) fun a => lamT PQ (fun _ => tt) fun g => app (kk2 (C0 + 3) g f) a,
    doc := "of a map `g` and a map `f` the other way, on a set of the domain of `f`: `g (f x) = x` for every `x` in it (Mathlib `Set.LeftInvOn g f s`)" },
  { phrase := phrase!"right inverse to $v$ on $v$", prenominal := false, ty := PQ,
    pred := close <| lamT (Q ⟶ P) (fun _ => tt) fun f => lamT SP (fun _ => tt) fun b => lamT PQ (fun _ => tt) fun g => app (kk2 (C0 + 4) g f) b,
    doc := "of a map `g` and a map `f` the other way, on a set of the domain of `g`: `f (g y) = y` for every `y` in it (Mathlib `Set.RightInvOn g f t`)" },
  { phrase := phrase!"inverse to $v$ from $v$ to $v$", prenominal := false, ty := PQ,
    pred := close <| lamT (Q ⟶ P) (fun _ => tt) fun f => lamT SQ (fun _ => tt) fun a => lamT SP (fun _ => tt) fun b => lamT PQ (fun _ => tt) fun g => app (app (kk2 (C0 + 5) g f) a) b,
    doc := "of a map `g` and a map `f` the other way, with a set `s` of the domain of `f` and a set `t` of its codomain: left inverse to `f` on `s` and right inverse to it on `t` (Mathlib `Set.InvOn g f s t`)" },
  { phrase := phrase!"with an extremum on $v$ at $v$", prenominal := false, ty := PQ,
    pred := close <| lamT SP (fun _ => tt) fun s => lamT P (fun _ => tt) fun a => lamT PQ (fun _ => tt) fun f => app (kk2 (C0 + 7) f s) a,
    doc := "of a map to a preordered set, a set of its domain and a point: the value at the point is the least or the greatest of the values on the set (Mathlib `IsExtrOn f s a`)" },
  { phrase := phrase!"in the chain closure", prenominal := false, ty := SP, pred := setP (k1 (C0 + 12)),
    doc := "of a subset of an ordered set: reached from the empty set by successor chains and unions (Mathlib `ChainClosure (· ≤ ·)`)" },
  { phrase := phrase!"maximal below $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun y => lamT P (fun _ => tt) fun x => k2 (C0 + 18) x y,
    doc := "of two elements of a Jordan-Hölder lattice: the first is a maximal subobject of the second (Mathlib `JordanHolderLattice.IsMaximal x y`)" },
  { phrase := phrase!"covered by $v$ translates of $v$", prenominal := false, ty := SP,
    pred := close <| lamT .real (fun _ => tt) fun c => lamT SP (fun _ => tt) fun b => lamT SP (fun _ => tt) fun a => app (k2 (C0 + 19) c a) b,
    doc := "of two subsets of a monoid: the first lies in the union of at most `K` left translates `x B` of the second (Mathlib `CovBySMul M K A B`)" },
  { phrase := phrase!"covered by $v$ additive translates of $v$", prenominal := false, ty := SP,
    pred := close <| lamT .real (fun _ => tt) fun c => lamT SP (fun _ => tt) fun b => lamT SP (fun _ => tt) fun a => app (k2 (C0 + 20) c a) b,
    doc := "of two subsets of an additive monoid: the first lies in the union of at most `K` translates `x + B` of the second (Mathlib `CovByVAdd M K A B`)" },
  { phrase := phrase!"$v$-approximate", prenominal := true, ty := SP,
    pred := close <| lamT .real (fun _ => tt) fun c => lamT SP (fun _ => tt) fun a => k2 (C0 + 21) c a,
    doc := "of a subset of a group: a `K`-approximate subgroup, which has `1`, is symmetric and whose square is covered by `K` translates of it (Mathlib `IsApproximateSubgroup K A`)" },
  { phrase := phrase!"bad in $v$", prenominal := false, ty := SEQ,
    pred := close <| lamT SP (fun _ => tt) fun a => lamT SEQ (fun _ => tt) fun x => k2 (C0 + 28) a x,
    doc := "of a sequence in an ordered set and a set: its terms are in the set and no term is at most a later one (Mathlib `Set.PartiallyWellOrderedOn.IsBadSeq (· ≤ ·) s`)" }]
-- «SegA3: notions»
def notions : List Notion := [
  { name := phrase!"kernel image of $v$ under $v$", ty := SP ⟶ PQ ⟶ SQ,
    value := close <| lamT SP (fun _ => tt) fun a => lamT PQ (fun _ => tt) fun f => kk2 (C0 + 6) f a,
    doc := "of a set and a map: the points of the codomain whose whole preimage lies in the set (Mathlib `Set.kernImage f s`)" },
  { name := phrase!"join of $v$", ty := RP ⟶ RP, value := .constAt (C0 + 8) [P],
    doc := "of a relation: two elements are related when both are related to a third (Mathlib `Relation.Join`)" },
  { name := phrase!"successor chain of $v$", ty := SP ⟶ SP, value := .constAt (C0 + 10) [P],
    doc := "of a subset of an ordered set: a chain that contains it properly where it is a chain that is not maximal, and the set itself otherwise (Mathlib `SuccChain (· ≤ ·)`)" },
  { name := phrase!"hausdorff maximal chain of $v$", ty := SP ⟶ SP, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 11),
    doc := "of an ordered set: the maximal chain that Hausdorff's maximality principle gives, the union of the chain closure (Mathlib `maxChain (· ≤ ·)`)" },
  { name := phrase!"pointwise meet of $v$ and $v$", ty := SP ⟶ SP ⟶ SP, value := .constAt (C0 + 13) [P],
    doc := "of two subsets of a lattice: the meets `a ⊓ b` of an element of each (Mathlib `s ⊼ t`, `HasInfs.infs`)" },
  { name := phrase!"pointwise join of $v$ and $v$", ty := SP ⟶ SP ⟶ SP, value := .constAt (C0 + 14) [P],
    doc := "of two subsets of a lattice: the joins `a ⊔ b` of an element of each (Mathlib `s ⊻ t`, `HasSups.sups`)" },
  { name := phrase!"code of $v$", ty := P ⟶ .real, value := .constAt (C0 + 15) [P],
    doc := "of an element of an encodable set: the natural number that encodes it (Mathlib `Encodable.encode`)" },
  { name := phrase!"decoding of $v$ in $v$", ty := .real ⟶ SP ⟶ P,
    value := close <| lamT .real (fun _ => tt) fun n => lamT SP (fun _ => tt) fun _ => k1 (C0 + 16) n,
    doc := "of a natural number in a denumerable set: the element with that code (Mathlib `Denumerable.ofNat`)" },
  { name := phrase!"order radical of $v$", ty := SP ⟶ P, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 17),
    doc := "of a complete lattice: the infimum of its coatoms (Mathlib `Order.radical`)" },
  { name := phrase!"ruzsa-szemerédi number of $v$", ty := SP ⟶ .real, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 22),
    doc := "of a finite set: the largest number of triangles of a locally linear graph on it, in which every edge is in exactly one triangle (Mathlib `ruzsaSzemerediNumber`)" },
  { name := phrase!"uv-compression of $v$ along $v$ and $v$", ty := P ⟶ P ⟶ P ⟶ P,
    value := close <| lamT P (fun _ => tt) fun a => lamT P (fun _ => tt) fun u => lamT P (fun _ => tt) fun v => app (k2 (C0 + 23) u v) a,
    doc := "of an element `a` of a generalized Boolean algebra along `u` and `v`: `(a ⊔ u) \\ v` where `u` is disjoint from `a` and `v ≤ a`, and `a` otherwise (Mathlib `UV.compress u v a`)" },
  { name := phrase!"transposition of $v$ and $v$", ty := P ⟶ P ⟶ P ⟶ P, value := .constAt (C0 + 24) [P],
    doc := "of two elements of a set: the map that exchanges them and fixes every other element (Mathlib `Equiv.swap a b`)" },
  { name := phrase!"function equal to $v$ on $v$ and to $v$ elsewhere", ty := PQ ⟶ SP ⟶ PQ ⟶ PQ,
    value := close <| lamT PQ (fun _ => tt) fun f => lamT SP (fun _ => tt) fun a => lamT PQ (fun _ => tt) fun g => app (kk2 (C0 + 25) a f) g,
    doc := "of two maps and a set of their domain: the map that is the first on the set and the second off it (Mathlib `Set.piecewise s f g`)" },
  { name := phrase!"coequalizer relation of $v$ and $v$", ty := PQ ⟶ PQ ⟶ (Q ⟶ Q ⟶ .prop),
    value := close <| lamT PQ (fun _ => tt) fun f => lamT PQ (fun _ => tt) fun g => kk2 (C0 + 27) f g,
    doc := "of two maps between the same sets: the relation of `f x` to `g x`, for every `x`, which generates the equivalence relation of their coequalizer (Mathlib `Function.Coequalizer.Rel f g`)" }]
-- «SegA3: notations»
def methods : List Method := []
end SegA3

-- (the numbers of the first open segment follow the closed ones)
#guard SegA3.K0 == SegE2.K0 + SegE2.classes.length
#guard SegA3.C0 == SegE2.C0 + SegE2.table.length

namespace SegB3
/-- The number of the first class of the segment, and of its first constant. -/
def K0 : Nat := 563
def C0 : Nat := 609
-- «SegB3: classes»
def classes : List TyCon := [
  -- (round 3: multiplication by nonnegative or positive elements and the order,
  -- Mathlib's `Algebra.Order.GroupWithZero.Defs`)
  { name := w!"monotone left multiplication by nonnegative elements", lean := w!"PosMulMono", needs := [0, 7, 32], prop := true }, -- K0 + 0
  { name := w!"monotone right multiplication by nonnegative elements", lean := w!"MulPosMono", needs := [0, 7, 32], prop := true }, -- K0 + 1
  { name := w!"strictly monotone left multiplication by positive elements", lean := w!"PosMulStrictMono", needs := [0, 7, 32], prop := true }, -- K0 + 2
  { name := w!"strictly monotone right multiplication by positive elements", lean := w!"MulPosStrictMono", needs := [0, 7, 32], prop := true }, -- K0 + 3
  { name := w!"strictly order-reflecting left multiplication by nonnegative elements", lean := w!"PosMulReflectLT", needs := [0, 7, 32], prop := true }, -- K0 + 4
  { name := w!"strictly order-reflecting right multiplication by nonnegative elements", lean := w!"MulPosReflectLT", needs := [0, 7, 32], prop := true }, -- K0 + 5
  { name := w!"order-reflecting left multiplication by positive elements", lean := w!"PosMulReflectLE", needs := [0, 7, 32], prop := true }, -- K0 + 6
  { name := w!"order-reflecting right multiplication by positive elements", lean := w!"MulPosReflectLE", needs := [0, 7, 32], prop := true }, -- K0 + 7
  -- (multiplication and addition that reflect the order: `Algebra.Order.Monoid.Unbundled.Defs`)
  { name := w!"order-reflecting left multiplication", lean := w!"MulLeftReflectLE", needs := [0, 30], prop := true }, -- K0 + 8
  { name := w!"strictly order-reflecting left multiplication", lean := w!"MulLeftReflectLT", needs := [0, 31], prop := true }, -- K0 + 9
  { name := w!"order-reflecting right multiplication", lean := w!"MulRightReflectLE", needs := [0, 30], prop := true }, -- K0 + 10
  { name := w!"strictly order-reflecting right multiplication", lean := w!"MulRightReflectLT", needs := [0, 31], prop := true }, -- K0 + 11
  { name := w!"strictly order-reflecting left addition", lean := w!"AddLeftReflectLT", needs := [6, 31], prop := true }, -- K0 + 12
  { name := w!"strictly order-reflecting right addition", lean := w!"AddRightReflectLT", needs := [6, 31], prop := true }, -- K0 + 13
  -- (magmas with and without an identity, affine monoids, self-adjoint decompositions)
  { name := w!"identity element", lean := w!"IsUnital", needs := [0], prop := true }, -- K0 + 14
  { name := w!"no identity element", lean := w!"IsNotUnital", needs := [0], prop := true }, -- K0 + 15
  { name := w!"affine monoid", lean := w!"IsAffineMonoid", needs := [80], prop := true }, -- K0 + 16
  { name := w!"affine additive monoid", lean := w!"IsAffineAddMonoid", needs := [169], prop := true }, -- K0 + 17
  { name := w!"self-adjoint decompositions", lean := w!"SelfAdjointDecompose", needs := [10, 93, 33], prop := true }, -- K0 + 18
  -- (of a module with a preorder over an ordered ring of the article: `Algebra.Order.Module.Defs`)
  { name := w!"monotone scalar multiplication by nonnegative scalars", lean := w!"PosSMulMono", args := [.par 1], needs := [32, 35], argNeeds := [10, 32], prop := true }, -- K0 + 19
  { name := w!"strictly monotone scalar multiplication by positive scalars", lean := w!"PosSMulStrictMono", args := [.par 1], needs := [32, 35], argNeeds := [10, 32], prop := true }, -- K0 + 20
  { name := w!"strictly order-reflecting scalar multiplication by nonnegative scalars", lean := w!"PosSMulReflectLT", args := [.par 1], needs := [32, 35], argNeeds := [10, 32], prop := true }, -- K0 + 21
  { name := w!"order-reflecting scalar multiplication by positive scalars", lean := w!"PosSMulReflectLE", args := [.par 1], needs := [32, 35], argNeeds := [10, 32], prop := true }, -- K0 + 22
  { name := w!"monotone scalar multiplication of nonnegative vectors", lean := w!"SMulPosMono", args := [.par 1], needs := [32, 35], argNeeds := [10, 32], prop := true }, -- K0 + 23
  { name := w!"strictly monotone scalar multiplication of positive vectors", lean := w!"SMulPosStrictMono", args := [.par 1], needs := [32, 35], argNeeds := [10, 32], prop := true }, -- K0 + 24
  { name := w!"strictly order-reflecting scalar multiplication of nonnegative vectors", lean := w!"SMulPosReflectLT", args := [.par 1], needs := [32, 35], argNeeds := [10, 32], prop := true }, -- K0 + 25
  { name := w!"order-reflecting scalar multiplication of positive vectors", lean := w!"SMulPosReflectLE", args := [.par 1], needs := [32, 35], argNeeds := [10, 32], prop := true }, -- K0 + 26
  { name := w!"ordered module", lean := w!"IsOrderedModule", args := [.par 1], needs := [32, 35], argNeeds := [10, 32], gives := [K0 + 19, K0 + 23], prop := true }, -- K0 + 27
  { name := w!"strictly ordered module", lean := w!"IsStrictOrderedModule", args := [.par 1], needs := [32, 35], argNeeds := [10, 32], gives := [K0 + 20, K0 + 24], prop := true }, -- K0 + 28
  -- (actions of a group of the article that can be cancelled: `Algebra.Group.Action.Defs`)
  { name := w!"left cancellative action", lean := w!"IsLeftCancelSMul", args := [.par 1], needs := [178], argNeeds := [4], prop := true }, -- K0 + 29
  { name := w!"cancellative action", lean := w!"IsCancelSMul", args := [.par 1], needs := [178], argNeeds := [4], gives := [K0 + 29], prop := true }, -- K0 + 30
  -- (non-associative algebras over a commutative ring of the article)
  { name := w!"left pre-Lie algebra", lean := w!"LeftPreLieAlgebra", args := [.par 1], needs := [SegB1.K0 + 43], argNeeds := [11], gives := [35] }, -- K0 + 31
  { name := w!"right pre-Lie algebra", lean := w!"RightPreLieAlgebra", args := [.par 1], needs := [SegB1.K0 + 44], argNeeds := [11], gives := [35] }, -- K0 + 32
  { name := w!"Lie-admissible algebra", lean := w!"LieAdmissibleAlgebra", args := [.par 1], needs := [SegB1.K0 + 45], argNeeds := [11], gives := [35] }, -- K0 + 33
  -- (of a module: `Algebra.NoZeroSMulDivisors.Defs`)
  { name := w!"no zero scalar divisors", lean := w!"NoZeroSMulDivisors", args := [.par 1], needs := [35], argNeeds := [10], prop := true }, -- K0 + 34
  -- (successors and predecessors by adding and subtracting one: `Algebra.Order.SuccPred`)
  { name := w!"successor by adding one", lean := w!"SuccAddOrder", needs := [32, 6, 1], gives := [165] }, -- K0 + 35
  { name := w!"predecessor by subtracting one", lean := w!"PredSubOrder", needs := [32, 9, 1], gives := [166] }, -- K0 + 36
  -- (division rounded down and up in a module over an ordered ring: `Algebra.Order.Floor.Div`)
  { name := w!"floor division", lean := w!"FloorDiv", args := [.par 1], needs := [33, 35], argNeeds := [10, 33] }, -- K0 + 37
  { name := w!"ceiling division", lean := w!"CeilDiv", args := [.par 1], needs := [33, 35], argNeeds := [10, 33] } -- K0 + 38
  ]
-- «SegB3: constants» `(type, TeX name, Lean name, the classes it needs)`
def table : List (Ty × Codes × Codes × List Ty) := [
  (P ⟶ .prop, w!"\\operatorname{AddLECancellable}", w!"Leanify.Types.IsAddLECancellableOf", [cls 6, cls 30]), -- C0 + 0
  (P ⟶ .prop, w!"\\operatorname{MulLECancellable}", w!"Leanify.Types.IsMulLECancellableOf", [cls 0, cls 30]), -- C0 + 1
  (P ⟶ P ⟶ P, w!"\\operatorname{gcdA}", w!"Leanify.Types.euclGcdAOf", [cls 59]),                           -- C0 + 2
  (P ⟶ P ⟶ P, w!"\\operatorname{gcdB}", w!"Leanify.Types.euclGcdBOf", [cls 59]),                           -- C0 + 3
  (P ⟶ P ⟶ P, w!"\\operatorname{leftMulResiduation}", w!"Leanify.Types.leftMulResiduationOf", [cls 79, cls 83]),   -- C0 + 4
  (P ⟶ P ⟶ P, w!"\\operatorname{rightMulResiduation}", w!"Leanify.Types.rightMulResiduationOf", [cls 79, cls 83]), -- C0 + 5
  (P ⟶ P ⟶ P, w!"\\operatorname{leftAddResiduation}", w!"Leanify.Types.leftAddResiduationOf", [cls 215, cls 83]),  -- C0 + 6
  (P ⟶ P ⟶ P, w!"\\operatorname{rightAddResiduation}", w!"Leanify.Types.rightAddResiduationOf", [cls 215, cls 83]), -- C0 + 7
  (P ⟶ P ⟶ .prop, w!"\\operatorname{RightDvd}", w!"Leanify.Types.IsRightDvdOf", [cls 79]),                 -- C0 + 8
  (P ⟶ P ⟶ P, w!"\\operatorname{pointReflection}", w!"Leanify.Types.pointReflectionOf", [cls 168 Q, clsOver 179 Q]), -- C0 + 9
  (P ⟶ P ⟶ P ⟶ P, w!"\\operatorname{toIcoMod}", w!"Leanify.Types.icoReductionOf", [cls 24, cls 34]),  -- C0 + 10
  (P ⟶ P ⟶ P ⟶ P, w!"\\operatorname{toIocMod}", w!"Leanify.Types.iocReductionOf", [cls 24, cls 34]),  -- C0 + 11
  (P ⟶ P ⟶ P ⟶ .real, w!"\\operatorname{toIcoDiv}", w!"Leanify.Types.icoQuotientOf", [cls 24, cls 34]), -- C0 + 12
  (P ⟶ P ⟶ P ⟶ .real, w!"\\operatorname{toIocDiv}", w!"Leanify.Types.iocQuotientOf", [cls 24, cls 34]), -- C0 + 13
  (P ⟶ Q ⟶ P, w!"\\operatorname{floorDiv}", w!"Leanify.Types.floorDivOf", [cls 10 Q, cls 33 Q, cls 24, cls 33, clsOver 35 Q, clsOver (K0 + 37) Q]), -- C0 + 14
  (P ⟶ Q ⟶ P, w!"\\operatorname{ceilDiv}", w!"Leanify.Types.ceilDivOf", [cls 10 Q, cls 33 Q, cls 24, cls 33, clsOver 35 Q, clsOver (K0 + 38) Q]), -- C0 + 15
  (.real, w!"\\operatorname{affdim}", w!"Leanify.Types.affineAddMonoidDimOf", [cls (SegB1.K0 + 9)])  -- C0 + 16
  ]
-- «SegB3: nouns of types»
def kinds : List Noun := [
  kind phrase!"affine monoid" phrase!"affine monoids" [80, K0 + 16] "a finitely generated, cancellative, torsion-free commutative monoid (Mathlib `IsAffineMonoid`)",
  kind phrase!"affine additive monoid" phrase!"affine additive monoids" [169, K0 + 17] "a finitely generated, cancellative, torsion-free additive commutative monoid (Mathlib `IsAffineAddMonoid`)",
  kind phrase!"linearly ordered additive abelian group" phrase!"linearly ordered additive abelian groups" [24, 34, 171] "an additive abelian group with a linear order for which addition is monotone (Mathlib `AddCommGroup`, `LinearOrder`, `IsOrderedAddMonoid`)",
  kindOver phrase!"ordered module" phrase!"ordered modules" [cls 24, cls 33, cls 171, clsOver 35 Q, clsOver (K0 + 27) Q] "over an ordered ring `R` of the article: an ordered additive abelian group with a module structure in which scalar multiplication by a nonnegative scalar and of a nonnegative vector is monotone (Mathlib `IsOrderedModule R M`)",
  kindOver phrase!"strictly ordered module" phrase!"strictly ordered modules" [cls 24, cls 33, cls 171, clsOver 35 Q, clsOver (K0 + 28) Q] "over an ordered ring `R` of the article: scalar multiplication by a positive scalar and of a positive vector is strictly monotone (Mathlib `IsStrictOrderedModule R M`)",
  kindOver phrase!"left cancellative action set" phrase!"left cancellative action sets" [clsOver 178 Q, clsOver (K0 + 29) Q] "over a group `G` of the article: `g • x = g • y` gives `x = y` (Mathlib `IsLeftCancelSMul G X`)",
  kindOver phrase!"cancellative action set" phrase!"cancellative action sets" [clsOver 178 Q, clsOver (K0 + 30) Q] "over a group `G` of the article: `g • x = g • y` gives `x = y` and `g • x = h • x` gives `g = h`, a free action (Mathlib `IsCancelSMul G X`)",
  kindOver phrase!"left pre-lie algebra" phrase!"left pre-lie algebras" [cls (SegB1.K0 + 43), clsOver (K0 + 31) Q] "over a commutative ring `R` of the article: a left pre-Lie ring with a compatible module structure (Mathlib `LeftPreLieAlgebra R L`)",
  kindOver phrase!"right pre-lie algebra" phrase!"right pre-lie algebras" [cls (SegB1.K0 + 44), clsOver (K0 + 32) Q] "over a commutative ring `R` of the article: a right pre-Lie ring with a compatible module structure (Mathlib `RightPreLieAlgebra R L`)",
  kindOver phrase!"lie-admissible algebra" phrase!"lie-admissible algebras" [cls (SegB1.K0 + 45), clsOver (K0 + 33) Q] "over a commutative ring `R` of the article: a Lie-admissible ring with a compatible module structure (Mathlib `LieAdmissibleAlgebra R L`)"
  ]
-- «SegB3: modifiers of nouns of types»
-- (a longer phrase before a shorter one that begins it: of two that fit, the first is read)
def kindMods : List Modifier := [
  { phrase := phrase!"with monotone left multiplication by nonnegative elements", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 0))),
    doc := "of a set with a multiplication, a zero and a preorder: `b ≤ c` gives `a * b ≤ a * c` for `0 ≤ a` (Mathlib `PosMulMono`)" },
  { phrase := phrase!"with monotone right multiplication by nonnegative elements", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 1))),
    doc := "`b ≤ c` gives `b * a ≤ c * a` for `0 ≤ a` (Mathlib `MulPosMono`)" },
  { phrase := phrase!"with strictly monotone left multiplication by positive elements", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 2))),
    doc := "`b < c` gives `a * b < a * c` for `0 < a` (Mathlib `PosMulStrictMono`)" },
  { phrase := phrase!"with strictly monotone right multiplication by positive elements", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 3))),
    doc := "`b < c` gives `b * a < c * a` for `0 < a` (Mathlib `MulPosStrictMono`)" },
  { phrase := phrase!"with strictly order-reflecting left multiplication by nonnegative elements", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 4))),
    doc := "`a * b < a * c` gives `b < c` for `0 ≤ a` (Mathlib `PosMulReflectLT`)" },
  { phrase := phrase!"with strictly order-reflecting right multiplication by nonnegative elements", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 5))),
    doc := "`b * a < c * a` gives `b < c` for `0 ≤ a` (Mathlib `MulPosReflectLT`)" },
  { phrase := phrase!"with order-reflecting left multiplication by positive elements", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 6))),
    doc := "`a * b ≤ a * c` gives `b ≤ c` for `0 < a` (Mathlib `PosMulReflectLE`)" },
  { phrase := phrase!"with order-reflecting right multiplication by positive elements", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 7))),
    doc := "`b * a ≤ c * a` gives `b ≤ c` for `0 < a` (Mathlib `MulPosReflectLE`)" },
  { phrase := phrase!"with order-reflecting left multiplication", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 8))),
    doc := "of a set with a multiplication and an order: `a * b ≤ a * c` gives `b ≤ c` (Mathlib `MulLeftReflectLE`)" },
  { phrase := phrase!"with strictly order-reflecting left multiplication", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 9))),
    doc := "`a * b < a * c` gives `b < c` (Mathlib `MulLeftReflectLT`)" },
  { phrase := phrase!"with order-reflecting right multiplication", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 10))),
    doc := "`b * a ≤ c * a` gives `b ≤ c` (Mathlib `MulRightReflectLE`)" },
  { phrase := phrase!"with strictly order-reflecting right multiplication", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 11))),
    doc := "`b * a < c * a` gives `b < c` (Mathlib `MulRightReflectLT`)" },
  { phrase := phrase!"with strictly order-reflecting left addition", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 12))),
    doc := "of a set with an addition and an order: `a + b < a + c` gives `b < c` (Mathlib `AddLeftReflectLT`)" },
  { phrase := phrase!"with strictly order-reflecting right addition", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 13))),
    doc := "`b + a < c + a` gives `b < c` (Mathlib `AddRightReflectLT`)" },
  { phrase := phrase!"with an identity element", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 14))),
    doc := "of a set with a multiplication: some `u` has `u * x = x = x * u` for all `x` (Mathlib `IsUnital`)" },
  { phrase := phrase!"without an identity element", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 15))),
    doc := "of a set with a multiplication: no `u` has `u * x = x = x * u` for all `x` (Mathlib `IsNotUnital`)" },
  { phrase := phrase!"with self-adjoint decompositions", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 18))),
    doc := "of an ordered star ring: every self-adjoint element is a difference of two nonnegative ones (Mathlib `SelfAdjointDecompose`)" },
  { phrase := phrase!"with monotone scalar multiplication by nonnegative scalars", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 19) Q)),
    doc := "of an ordered module over an ordered ring: `x ≤ y` gives `c • x ≤ c • y` for `0 ≤ c` (Mathlib `PosSMulMono R M`)" },
  { phrase := phrase!"with strictly monotone scalar multiplication by positive scalars", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 20) Q)),
    doc := "`x < y` gives `c • x < c • y` for `0 < c` (Mathlib `PosSMulStrictMono R M`)" },
  { phrase := phrase!"with strictly order-reflecting scalar multiplication by nonnegative scalars", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 21) Q)),
    doc := "`c • x < c • y` gives `x < y` for `0 ≤ c` (Mathlib `PosSMulReflectLT R M`)" },
  { phrase := phrase!"with order-reflecting scalar multiplication by positive scalars", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 22) Q)),
    doc := "`c • x ≤ c • y` gives `x ≤ y` for `0 < c` (Mathlib `PosSMulReflectLE R M`)" },
  { phrase := phrase!"with monotone scalar multiplication of nonnegative vectors", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 23) Q)),
    doc := "`c ≤ d` gives `c • x ≤ d • x` for `0 ≤ x` (Mathlib `SMulPosMono R M`)" },
  { phrase := phrase!"with strictly monotone scalar multiplication of positive vectors", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 24) Q)),
    doc := "`c < d` gives `c • x < d • x` for `0 < x` (Mathlib `SMulPosStrictMono R M`)" },
  { phrase := phrase!"with strictly order-reflecting scalar multiplication of nonnegative vectors", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 25) Q)),
    doc := "`c • x < d • x` gives `c < d` for `0 ≤ x` (Mathlib `SMulPosReflectLT R M`)" },
  { phrase := phrase!"with order-reflecting scalar multiplication of positive vectors", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 26) Q)),
    doc := "`c • x ≤ d • x` gives `c ≤ d` for `0 < x` (Mathlib `SMulPosReflectLE R M`)" },
  { phrase := phrase!"without zero scalar divisors", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 34) Q)),
    doc := "of a module over a ring: `c • x = 0` gives `c = 0` or `x = 0` (Mathlib `NoZeroSMulDivisors R M`)" },
  { phrase := phrase!"with successor given by adding one", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 35))),
    doc := "of a preordered set with an addition and a `1`: an order with successors, the successor of `x` being `x + 1` (Mathlib `SuccAddOrder`)" },
  { phrase := phrase!"with predecessor given by subtracting one", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 36))),
    doc := "of a preordered set with a subtraction and a `1`: an order with predecessors, the predecessor of `x` being `x - 1` (Mathlib `PredSubOrder`)" },
  { phrase := phrase!"with floor division", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 37) Q)),
    doc := "of an ordered module over an ordered ring: for every `a > 0`, `x ↦ a • x` has a right adjoint `b ↦ b ⌊/⌋ a` (Mathlib `FloorDiv R M`)" },
  { phrase := phrase!"with ceiling division", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 38) Q)),
    doc := "of an ordered module over an ordered ring: for every `a > 0`, `x ↦ a • x` has a left adjoint `b ↦ b ⌈/⌉ a` (Mathlib `CeilDiv R M`)" }
  ]
-- «SegB3: nouns»
def nouns : List Noun := [
  { sing := phrase!"right divisor", plural := phrase!"right divisors", ty := P, pred := close (lamT P (fun _ => tt) fun _ => tt), needsArg := true,
    arg := some ([w!"of"], P, close <| lamT P (fun _ => tt) fun b => lamT P (fun _ => tt) fun a => k2 (C0 + 8) a b),
    doc := "of an element of a semigroup: `a` with `b = c * a` for some `c` (Mathlib `RightDvd a b`, `a ∣ᵣ b`, of `a`, a right divisor of `b`)" }
  ]
-- «SegB3: modifiers»
def mods : List Modifier := [
  elemAdj phrase!"additively order-cancellable" (k1 (C0 + 0)) "of an element of a set with an addition and an order: `a + b ≤ a + c` gives `b ≤ c` (Mathlib `AddLECancellable`)",
  elemAdj phrase!"order-cancellable" (k1 (C0 + 1)) "of an element of a set with a multiplication and an order: `a * b ≤ a * c` gives `b ≤ c` (Mathlib `MulLECancellable`)"
  ]
-- «SegB3: notions»
def notions : List Notion := [
  { name := phrase!"first bézout coefficient of $v$ and $v$", ty := P ⟶ P ⟶ P, value := .constAt (C0 + 2) [P],
    doc := "of two elements `a`, `b` of a euclidean domain: the `s` of the euclidean algorithm with `gcd a b = a * s + b * t` (Mathlib `EuclideanDomain.gcdA`)" },
  { name := phrase!"second bézout coefficient of $v$ and $v$", ty := P ⟶ P ⟶ P, value := .constAt (C0 + 3) [P],
    doc := "the `t` of the euclidean algorithm with `gcd a b = a * s + b * t` (Mathlib `EuclideanDomain.gcdB`)" },
  { name := phrase!"left residuation of $v$ and $v$", ty := P ⟶ P ⟶ P, value := .constAt (C0 + 4) [P],
    doc := "of two elements `x`, `y` of a quantale: the supremum of the `z` with `z * x ≤ y` (Mathlib `x ⇨ₗ y`, `Quantale.leftMulResiduation`)" },
  { name := phrase!"right residuation of $v$ and $v$", ty := P ⟶ P ⟶ P, value := .constAt (C0 + 5) [P],
    doc := "the supremum of the `z` with `x * z ≤ y` (Mathlib `x ⇨ᵣ y`, `Quantale.rightMulResiduation`)" },
  { name := phrase!"left additive residuation of $v$ and $v$", ty := P ⟶ P ⟶ P, value := .constAt (C0 + 6) [P],
    doc := "of two elements `x`, `y` of an additive quantale: the supremum of the `z` with `z + x ≤ y` (Mathlib `AddQuantale.leftAddResiduation`)" },
  { name := phrase!"right additive residuation of $v$ and $v$", ty := P ⟶ P ⟶ P, value := .constAt (C0 + 7) [P],
    doc := "the supremum of the `z` with `x + z ≤ y` (Mathlib `AddQuantale.rightAddResiduation`)" },
  { name := phrase!"point reflection of $v$ through $v$", ty := P ⟶ P ⟶ P,
    value := close <| lamT P (fun _ => tt) fun y => lamT P (fun _ => tt) fun x => app2 (lift (.constAt (C0 + 9) [P, Q])) x y,
    doc := "of a point `y` of an affine space through a point `x`: `x -ᵥ y +ᵥ x` (Mathlib `Equiv.pointReflection x y`)" },
  { name := phrase!"left-closed reduction of $v$ modulo $v$ from $v$", ty := P ⟶ P ⟶ P ⟶ P, value := .constAt (C0 + 10) [P],
    doc := "of `b` modulo a period `p > 0` from `a`, in an archimedean linearly ordered additive group: `b` reduced into `[a, a + p)`, and `b` where `p ≤ 0` (Mathlib `toIcoMod`)" },
  { name := phrase!"right-closed reduction of $v$ modulo $v$ from $v$", ty := P ⟶ P ⟶ P ⟶ P, value := .constAt (C0 + 11) [P],
    doc := "`b` reduced into `(a, a + p]`, and `b` where `p ≤ 0` (Mathlib `toIocMod`)" },
  { name := phrase!"left-closed quotient of $v$ modulo $v$ from $v$", ty := P ⟶ P ⟶ P ⟶ .real, value := .constAt (C0 + 12) [P],
    doc := "the integer `n` with `b - n • p` in `[a, a + p)`, and `0` where `p ≤ 0` (Mathlib `toIcoDiv`)" },
  { name := phrase!"right-closed quotient of $v$ modulo $v$ from $v$", ty := P ⟶ P ⟶ P ⟶ .real, value := .constAt (C0 + 13) [P],
    doc := "the integer `n` with `b - n • p` in `(a, a + p]`, and `0` where `p ≤ 0` (Mathlib `toIocDiv`)" },
  { name := phrase!"floor division of $v$ by $v$", ty := P ⟶ Q ⟶ P, value := .constAt (C0 + 14) [P, Q],
    doc := "of a vector `b` by a scalar `a > 0` of a module with floor division: the greatest `c` with `a • c ≤ b`, `0` where `a ≤ 0` (Mathlib `b ⌊/⌋ a`, `FloorDiv.floorDiv`)" },
  { name := phrase!"ceiling division of $v$ by $v$", ty := P ⟶ Q ⟶ P, value := .constAt (C0 + 15) [P, Q],
    doc := "of a vector `b` by a scalar `a > 0` of a module with ceiling division: the least `c` with `b ≤ a • c`, `0` where `a ≤ 0` (Mathlib `b ⌈/⌉ a`, `CeilDiv.ceilDiv`)" },
  { name := phrase!"affine monoid dimension of $v$", ty := SP ⟶ .real, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 16),
    doc := "of a cancellative additive commutative monoid `M`: the rank of its Grothendieck group, the least `n` with `M` in `ℤⁿ` for an affine monoid (Mathlib `AffineAddMonoid.dim`)" }
  ]
-- «SegB3: notations»
def methods : List Method := []
end SegB3
#guard SegB3.K0 == SegA3.K0 + SegA3.classes.length
#guard SegB3.C0 == SegA3.C0 + SegA3.table.length

namespace SegC3
/-- The number of the first class of the segment, and of its first constant. -/
def K0 : Nat := 602
def C0 : Nat := 626
-- «SegC3: classes»
def classes : List TyCon := [
  -- (round 3: properties of topological spaces, of ordered topological spaces, of bornologies)
  { name := w!"non-Lindelof", lean := w!"NonLindelofSpace", needs := [13], prop := true },                   -- K0 + 0
  { name := w!"Tietze extension property", lean := w!"Leanify.Types.HasTietzeExtension", needs := [13], prop := true }, -- K0 + 1
  { name := w!"monotone convergence to suprema", lean := w!"SupConvergenceClass", needs := [32, 13], prop := true }, -- K0 + 2
  { name := w!"monotone convergence to infima", lean := w!"InfConvergenceClass", needs := [32, 13], prop := true }, -- K0 + 3
  { name := w!"neighbourhoods bounded above", lean := w!"BoundedLENhdsClass", needs := [32, 13], prop := true },   -- K0 + 4
  { name := w!"neighbourhoods bounded below", lean := w!"BoundedGENhdsClass", needs := [32, 13], prop := true },   -- K0 + 5
  { name := w!"open upper and lower closures", lean := w!"HasUpperLowerClosure", needs := [13, 32], prop := true }, -- K0 + 6
  { name := w!"order bornology", lean := w!"IsOrderBornology", needs := [SegC2.K0 + 35, 32], prop := true },      -- K0 + 7
  { name := w!"continuous division", lean := w!"ContinuousDiv", needs := [13, 4], prop := true },                 -- K0 + 8
  { name := w!"locally contractible", lean := w!"Leanify.Types.IsLocallyContractibleSpace", needs := [13], prop := true }, -- K0 + 9
  { name := w!"delta-generated", lean := w!"Leanify.Types.IsDeltaGeneratedSpace", needs := [13], prop := true }, -- K0 + 10
  { name := w!"Scott topology", lean := w!"Leanify.Types.IsScottTopology", needs := [32, 13], prop := true },     -- K0 + 11
  { name := w!"extended distance", lean := w!"EDist" },                                                         -- K0 + 12
  { name := w!"module topology", lean := w!"IsModuleTopology", args := [.par 1], needs := [13, 35], argNeeds := [10, 13], prop := true }, -- K0 + 13
  { name := w!"projective", lean := w!"Leanify.Types.IsCompactT2Projective", needs := [13], prop := true }, -- K0 + 14
  { name := w!"H-space", lean := w!"HSpace", needs := [13] },                                                  -- K0 + 15
  -- (topological torsors and actions over another type of the article)
  { name := w!"topological affine space", lean := w!"Leanify.Types.IsTopologicalAddTorsorOver", args := [.par 1], needs := [13, 179], argNeeds := [168, 13], prop := true }, -- K0 + 16
  { name := w!"topological torsor", lean := w!"Leanify.Types.IsTopologicalTorsorOver", args := [.par 1], needs := [13, SegB1.K0 + 53], argNeeds := [4, 13], prop := true }, -- K0 + 17
  { name := w!"continuous additive action", lean := w!"ContinuousVAdd", args := [.par 1], needs := [13, SegB1.K0 + 54], argNeeds := [167, 13], prop := true }, -- K0 + 18
  { name := w!"uniformly continuous translations", lean := w!"UniformContinuousConstSMul", args := [.par 1], needs := [144, 178], argNeeds := [4], prop := true }, -- K0 + 19
  { name := w!"uniformly continuous additive translations", lean := w!"UniformContinuousConstVAdd", args := [.par 1], needs := [144, SegB1.K0 + 54], argNeeds := [167], prop := true }, -- K0 + 20
  { name := w!"proper translations", lean := w!"ProperConstSMul", args := [.par 1], needs := [13, 178], argNeeds := [4], prop := true }, -- K0 + 21
  { name := w!"proper additive translations", lean := w!"ProperConstVAdd", args := [.par 1], needs := [13, SegB1.K0 + 54], argNeeds := [167], prop := true }, -- K0 + 22
  { name := w!"Scott-Hausdorff topology", lean := w!"Leanify.Types.IsScottHausdorffTopology", needs := [32, 13], prop := true }, -- K0 + 23
  { name := w!"weak extended metric space", lean := w!"WeakEMetricSpace", needs := [13] },                       -- K0 + 24
  { name := w!"linear topology", lean := w!"IsLinearTopology", args := [.par 1], needs := [24, 35, 13], argNeeds := [10], prop := true }] -- K0 + 25
-- «SegC3: constants» `(type, TeX name, Lean name, the classes it needs)`
def table : List (Ty × Codes × Codes × List Ty) := [
  -- (round 3: maps, subsets and points of spaces, and numbers of spaces)
  (PQ ⟶ SP ⟶ P ⟶ .prop, w!"\\operatorname{LowerSemicontinuousWithinAt}", w!"Leanify.Types.LowerSemicontinuousWithinAtOf", [cls 13, cls 32 Q]), -- C0 + 0
  (PQ ⟶ SP ⟶ P ⟶ .prop, w!"\\operatorname{UpperSemicontinuousWithinAt}", w!"Leanify.Types.UpperSemicontinuousWithinAtOf", [cls 13, cls 32 Q]), -- C0 + 1
  (PQ ⟶ .prop, w!"\\operatorname{RightContinuous}", w!"Leanify.Types.IsRightContinuousMap", [cls 13, cls 32, cls 13 Q]), -- C0 + 2
  (PQ ⟶ .prop, w!"\\operatorname{LeftContinuous}", w!"Leanify.Types.IsLeftContinuousMap", [cls 13, cls 32, cls 13 Q]),   -- C0 + 3
  (PQ ⟶ .prop, w!"\\operatorname{Cadlag}", w!"Leanify.Types.IsCadlagMap", [cls 13, cls 32, cls 13 Q]),                   -- C0 + 4
  (PQ ⟶ .prop, w!"\\operatorname{Caglad}", w!"Leanify.Types.IsCagladMap", [cls 13, cls 32, cls 13 Q]),                   -- C0 + 5
  (SP ⟶ .prop, w!"\\operatorname{LocallyConstructible}", w!"Leanify.Types.IsLocallyConstructibleSet", [cls 13]),         -- C0 + 6
  (SP ⟶ .prop, w!"\\operatorname{Clopenable}", w!"Leanify.Types.IsClopenableSet", [cls 13]),                             -- C0 + 7
  (PQ ⟶ .prop, w!"\\operatorname{SeqContinuous}", w!"Leanify.Types.IsSeqContinuousMap", [cls 13, cls 13 Q]),            -- C0 + 8
  (PQ ⟶ SP ⟶ .prop, w!"\\operatorname{LocallyLipschitzOn}", w!"Leanify.Types.LocallyLipschitzOnOf", [cls 196, cls 196 Q]), -- C0 + 9
  (PQ ⟶ .prop, w!"\\operatorname{CompactMulSupport}", w!"Leanify.Types.HasCompactMulSupportOf", [cls 13, cls 1 Q]),     -- C0 + 10
  (PQ ⟶ SP, w!"\\operatorname{mulTSupport}", w!"Leanify.Types.mulTSupportOf", [cls 13, cls 1 Q]),                       -- C0 + 11
  (SP ⟶ SP, w!"\\operatorname{perfectKernel}", w!"Leanify.Types.perfectKernelOf", [cls 13]),                             -- C0 + 12
  (SP, w!"\\operatorname{ClosedPoints}", w!"Leanify.Types.closedPointsOf", [cls 13]),                                    -- C0 + 13
  (PQ ⟶ SP ⟶ P ⟶ P ⟶ .real, w!"\\operatorname{variationOnFromTo}", w!"Leanify.Types.variationOnFromToOf", [cls 34, cls 196 Q]), -- C0 + 14
  (SP ⟶ .prop, w!"\\operatorname{HereditarilyLindelof}", w!"Leanify.Types.IsHereditarilyLindelofSet", [cls 13]),        -- C0 + 15
  (SP ⟶ .prop, w!"\\operatorname{ScottOpen}", w!"Leanify.Types.IsScottOpenSet", [cls 222]),                              -- C0 + 16
  (PQ ⟶ .prop, w!"\\operatorname{LocallyFiniteSupport}", w!"Leanify.Types.HasLocallyFiniteSupport", [cls 13, cls 7 Q]), -- C0 + 17
  (SP ⟶ .real, w!"\\operatorname{infsep}", w!"Leanify.Types.infsepOf", [cls 196]),                                       -- C0 + 18
  (PQ ⟶ P ⟶ Q, w!"\\operatorname{leftLim}", w!"Leanify.Types.leftLimOf", [cls 34, cls 13 Q]),                           -- C0 + 19
  (PQ ⟶ P ⟶ Q, w!"\\operatorname{rightLim}", w!"Leanify.Types.rightLimOf", [cls 34, cls 13 Q]),                         -- C0 + 20
  (PQ ⟶ SP ⟶ .prop, w!"\\operatorname{LocallyBoundedVariationOn}", w!"Leanify.Types.LocallyBoundedVariationOnOf", [cls 34, cls 196 Q]), -- C0 + 21
  (SP ⟶ SP ⟶ .prop, w!"\\operatorname{Absorbs}", w!"Leanify.Types.AbsorbsOf", [cls 26, clsR 27]),                       -- C0 + 22
  (PQ ⟶ P ⟶ .prop, w!"\\operatorname{LocalExtr}", w!"Leanify.Types.IsLocalExtrOf", [cls 13, cls 32 Q]),                 -- C0 + 23
  (PQ ⟶ SP ⟶ P ⟶ .prop, w!"\\operatorname{LocalMaxOn}", w!"Leanify.Types.IsLocalMaxOnOf", [cls 13, cls 32 Q]),         -- C0 + 24
  (PQ ⟶ SP ⟶ P ⟶ .prop, w!"\\operatorname{LocalMinOn}", w!"Leanify.Types.IsLocalMinOnOf", [cls 13, cls 32 Q]),         -- C0 + 25
  (PQ ⟶ SP ⟶ P ⟶ .prop, w!"\\operatorname{LocalExtrOn}", w!"Leanify.Types.IsLocalExtrOnOf", [cls 13, cls 32 Q]),       -- C0 + 26
  (SP ⟶ P ⟶ .prop, w!"\\operatorname{LocallyClosedAt}", w!"Leanify.Types.IsLocallyClosedAtOf", [cls 13]),            -- C0 + 27
  (.real ⟶ .prop, w!"\\operatorname{SmallIndDimLT}", w!"Leanify.Types.SmallInductiveDimLTOf", [cls 13]),                 -- C0 + 28
  (.real ⟶ .prop, w!"\\operatorname{SmallIndDimLE}", w!"Leanify.Types.SmallInductiveDimLEOf", [cls 13]),                 -- C0 + 29
  (SP ⟶ SP ⟶ .prop, w!"\\operatorname{HasSeparatingCover}", w!"Leanify.Types.HasSeparatingCoverOf", [cls 13]),          -- C0 + 30
  (SP ⟶ .prop, w!"\\operatorname{OrderGenerating}", w!"Leanify.Types.IsOrderGeneratingSet", [cls 83])]                   -- C0 + 31
-- «SegC3: nouns of types»
def kinds : List Noun := [
  kind phrase!"conditionally complete linearly ordered topological space" phrase!"conditionally complete linearly ordered topological spaces" [13, 200] "a topological space with a conditionally complete linear order (Mathlib `TopologicalSpace`, `ConditionallyCompleteLinearOrder`)",
  kind phrase!"set with an extended distance" phrase!"sets with an extended distance" [K0 + 12] "a set with a function `edist` to `[0, ∞]` (Mathlib `EDist`)",
  kind phrase!"ordered bornological set" phrase!"ordered bornological sets" [33, SegC2.K0 + 35] "a partially ordered set with a bornology (Mathlib `PartialOrder`, `Bornology`)",
  kind phrase!"H-space" phrase!"H-spaces" [13, K0 + 15] "a topological space with a continuous multiplication that has a neutral element up to homotopy (Mathlib `HSpace`)",
  kind phrase!"weak extended metric space" phrase!"weak extended metric spaces" [13, K0 + 24] "a topological space with an extended distance that separates points and gives a topology at most as fine as its own, the same on the balls of finite radius (Mathlib `WeakEMetricSpace`)",
  kindOver phrase!"topological affine space" phrase!"topological affine spaces" [cls 13, clsOver 179 Q, clsOver (K0 + 16) Q] "over a topological additive group `V` of the article: an affine space with a topology in which `v +ᵥ p` and `p -ᵥ q` are continuous (Mathlib `IsTopologicalAddTorsor P`)",
  kindOver phrase!"topological torsor" phrase!"topological torsors" [cls 13, clsOver (SegB1.K0 + 53) Q, clsOver (K0 + 17) Q] "over a topological group `G` of the article: a torsor with a topology in which `g • p` and `p /ₛ q` are continuous (Mathlib `IsTopologicalTorsor P`)"]
/-- A phrase after a noun of types (`a space $X$ with continuous division`, `$X$ has
continuous division`): the type has the class `c` too. -/
def kindWith (p : Phrase) (c : Nat) (doc : String) : Modifier :=
  { phrase := p, prenominal := false, ty := .kind 0, doc, pred := .lam (.kind 0) .tt (.inst (cls c)) }
-- «SegC3: modifiers of nouns of types»
def kindMods : List Modifier := [
  kindAdj phrase!"nonlindelöf" (K0 + 0) "`non-Lindelöf`, of a topological space: it is not Lindelöf (Mathlib `NonLindelofSpace`)",
  kindAdj phrase!"nonlindelof" (K0 + 0) "(Mathlib `NonLindelofSpace`)",
  kindWith phrase!"with the Tietze extension property" (K0 + 1) "of a topological space: every continuous map to it from a closed subset of a normal space extends to the whole space (Mathlib `TietzeExtension`)",
  kindWith phrase!"with monotone convergence to suprema" (K0 + 2) "of an ordered topological space: a monotone family tends to its supremum (Mathlib `SupConvergenceClass`)",
  kindWith phrase!"with monotone convergence to infima" (K0 + 3) "of an ordered topological space: an antitone family tends to its infimum (Mathlib `InfConvergenceClass`)",
  kindWith phrase!"with neighbourhoods bounded above" (K0 + 4) "of an ordered topological space: every point has a neighbourhood bounded above (Mathlib `BoundedLENhdsClass`)",
  kindWith phrase!"with neighborhoods bounded above" (K0 + 4) "(Mathlib `BoundedLENhdsClass`)",
  kindWith phrase!"with neighbourhoods bounded below" (K0 + 5) "of an ordered topological space: every point has a neighbourhood bounded below (Mathlib `BoundedGENhdsClass`)",
  kindWith phrase!"with neighborhoods bounded below" (K0 + 5) "(Mathlib `BoundedGENhdsClass`)",
  kindWith phrase!"with open upper and lower closures" (K0 + 6) "of an ordered topological space: the upper and the lower closure of an open set are open (Mathlib `HasUpperLowerClosure`)",
  kindWith phrase!"with the order bornology" (K0 + 7) "of an ordered set with a bornology: its bounded sets are those bounded above and below (Mathlib `IsOrderBornology`)",
  kindWith phrase!"with continuous division" (K0 + 8) "of a group with a topology: `(x, y) ↦ x / y` is continuous (Mathlib `ContinuousDiv`)",
  kindAdj phrase!"locally contractible" (K0 + 9) "of a topological space: in every neighbourhood of a point lies one whose inclusion is null-homotopic (Mathlib `LocallyContractibleSpace`)",
  kindWith phrase!"with the Scott topology" (K0 + 11) "of an ordered topological space: its open sets are the upper sets that every directed set with a supremum in them meets (Mathlib `Topology.IsScott α Set.univ`)",
  { phrase := phrase!"with the module topology", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (Tm.mkAnd (.inst (cls 13)) (.inst (clsOver (K0 + 13) Q))),
    doc := "of a module over a topological ring: a topology, the finest that makes addition and scalar multiplication continuous (Mathlib `IsModuleTopology R M`)" },
  kindAdj phrase!"projective" (K0 + 14) "of a topological space: a projective object among compact Hausdorff spaces, continuous maps to the target of a continuous surjection lift along it (Mathlib `CompactT2.Projective`)",
  kindWith phrase!"with the Scott-Hausdorff topology" (K0 + 23) "of an ordered topological space: its open sets are the sets that every directed set with a supremum in them meets in a tail (Mathlib `Topology.IsScottHausdorff α Set.univ`)",
  { phrase := phrase!"with a linear topology", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (Tm.mkAnd (.inst (cls 13)) (.inst (clsOver (K0 + 25) Q))),
    doc := "of a module over a ring: a topology in which the open submodules are a basis of neighbourhoods of `0` (Mathlib `IsLinearTopology R M`)" },
  { phrase := phrase!"with continuous additive action", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (Tm.mkAnd (.inst (cls 13)) (.inst (clsOver (K0 + 18) Q))),
    doc := "of a set with an additive action of a topological additive monoid: a topology in which `(g, x) ↦ g +ᵥ x` is continuous (Mathlib `ContinuousVAdd G X`)" },
  { phrase := phrase!"with uniformly continuous translations", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (Tm.mkAnd (.inst (cls 144)) (.inst (clsOver (K0 + 19) Q))),
    doc := "of a set with an action of a group: a uniformity in which every `x ↦ g • x` is uniformly continuous (Mathlib `UniformContinuousConstSMul G X`)" },
  { phrase := phrase!"with uniformly continuous additive translations", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (Tm.mkAnd (.inst (cls 144)) (.inst (clsOver (K0 + 20) Q))),
    doc := "of a set with an additive action: a uniformity in which every `x ↦ g +ᵥ x` is uniformly continuous (Mathlib `UniformContinuousConstVAdd G X`)" },
  { phrase := phrase!"with proper translations", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (Tm.mkAnd (.inst (cls 13)) (.inst (clsOver (K0 + 21) Q))),
    doc := "of a set with an action of a group: a topology in which every `x ↦ g • x` is a proper map (Mathlib `ProperConstSMul G X`)" },
  { phrase := phrase!"with proper additive translations", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (Tm.mkAnd (.inst (cls 13)) (.inst (clsOver (K0 + 22) Q))),
    doc := "of a set with an additive action: a topology in which every `x ↦ g +ᵥ x` is a proper map (Mathlib `ProperConstVAdd G X`)" },
  kindAdj phrase!"delta-generated" (K0 + 10) "of a topological space: its topology is generated by the continuous maps from the spaces `ℝⁿ` (Mathlib `DeltaGeneratedSpace`)",
  kindNum phrase!"of small inductive dimension less than $v$" (.app (.constAt (C0 + 28) [P]) (.loc 1))
    "of a topological space: empty below `0`, below `n + 1` with a basis of open sets whose frontiers are below `n` (Mathlib `HasSmallInductiveDimensionLT X n`, `n` a natural number)",
  kindNum phrase!"of small inductive dimension at most $v$" (.app (.constAt (C0 + 29) [P]) (.loc 1))
    "of a topological space: of small inductive dimension less than `n + 1` (Mathlib `HasSmallInductiveDimensionLE X n`, `n` a natural number)"]
-- «SegC3: nouns»
def nouns : List Noun := [
  -- (nouns, not adjectives: the words are an adjective of spaces too)
  subsetNoun phrase!"hereditarily lindelöf set" phrase!"hereditarily lindelöf sets" (k1 (C0 + 15)) "of a topological space: every subset of it is Lindelöf (Mathlib `IsHereditarilyLindelof`)",
  subsetNoun phrase!"hereditarily lindelof set" phrase!"hereditarily lindelof sets" (k1 (C0 + 15)) "(Mathlib `IsHereditarilyLindelof`)",
  subsetNoun phrase!"hereditarily lindelöf subset" phrase!"hereditarily lindelöf subsets" (k1 (C0 + 15)) "(Mathlib `IsHereditarilyLindelof`)",
  subsetNoun phrase!"hereditarily lindelof subset" phrase!"hereditarily lindelof subsets" (k1 (C0 + 15)) "(Mathlib `IsHereditarilyLindelof`)"]
-- «SegC3: modifiers»
def mods : List Modifier := [
  { phrase := phrase!"lower semicontinuous at $v$ within $v$", prenominal := false, ty := PQ,
    pred := close <| lamT P (fun _ => tt) fun x => lamT SP (fun _ => tt) fun a => lamT PQ (fun _ => tt) fun f => app (kk2 (C0 + 0) f a) x,
    doc := "of a map from a topological space to an ordered set, a point and a set of its domain (Mathlib `LowerSemicontinuousWithinAt`)" },
  { phrase := phrase!"upper semicontinuous at $v$ within $v$", prenominal := false, ty := PQ,
    pred := close <| lamT P (fun _ => tt) fun x => lamT SP (fun _ => tt) fun a => lamT PQ (fun _ => tt) fun f => app (kk2 (C0 + 1) f a) x,
    doc := "of a map from a topological space to an ordered set, a point and a set of its domain (Mathlib `UpperSemicontinuousWithinAt`)" },
  mapAdj phrase!"right-continuous" (kk1 (C0 + 2)) "of a map from an ordered topological space to a topological space: continuous at every point within the points above it (Mathlib `IsRightContinuous`)",
  mapAdj phrase!"right continuous" (kk1 (C0 + 2)) "(Mathlib `IsRightContinuous`)",
  mapAdj phrase!"left-continuous" (kk1 (C0 + 3)) "of a map from an ordered topological space to a topological space: continuous at every point within the points below it (Mathlib `IsLeftContinuous`)",
  mapAdj phrase!"left continuous" (kk1 (C0 + 3)) "(Mathlib `IsLeftContinuous`)",
  mapAdj phrase!"càdlàg" (kk1 (C0 + 4)) "of a map from an ordered topological space: right-continuous with left limits (Mathlib `IsCadlag`)",
  mapAdj phrase!"cadlag" (kk1 (C0 + 4)) "(Mathlib `IsCadlag`)",
  mapAdj phrase!"càglàd" (kk1 (C0 + 5)) "of a map from an ordered topological space: left-continuous with right limits (Mathlib `IsCaglad`)",
  mapAdj phrase!"caglad" (kk1 (C0 + 5)) "(Mathlib `IsCaglad`)",
  preS phrase!"locally constructible" (k1 (C0 + 6)) "of a subset of a topological space: every point has an open neighbourhood in which it is constructible (Mathlib `Topology.IsLocallyConstructible`)",
  preS phrase!"clopenable" (k1 (C0 + 7)) "of a subset of a topological space: a finer Polish topology makes it clopen (Mathlib `PolishSpace.IsClopenable`)",
  mapAdj phrase!"sequentially continuous" (kk1 (C0 + 8)) "of a map between topological spaces: it maps convergent sequences to convergent sequences with the image of the limit (Mathlib `SeqContinuous`)",
  { phrase := phrase!"locally Lipschitz on $v$", prenominal := false, ty := PQ,
    pred := close <| lamT SP (fun _ => tt) fun s => lamT PQ (fun _ => tt) fun f => kk2 (C0 + 9) f s,
    doc := "of a map between (pseudo)metric spaces and a set of its domain: Lipschitz on a neighbourhood in the set of each of its points (Mathlib `LocallyLipschitzOn`)" },
  { phrase := phrase!"with compact multiplicative support", prenominal := false, ty := PQ, pred := mapP (kk1 (C0 + 10)),
    doc := "of a map on a topological space to a set with a `1`: the closure of the points where it is not `1` is compact (Mathlib `HasCompactMulSupport`)" },
  preS phrase!"order-generating" (k1 (C0 + 31)) "of a subset of a complete lattice: every element is the infimum of a part of it (Mathlib `PrimitiveSpectrum.OrderGenerates`)",
  preS phrase!"scott-open" (k1 (C0 + 16)) "of a subset of an omega-complete partial order: its indicator is omega-Scott continuous (Mathlib `Scott.IsOpen`)",
  { phrase := phrase!"with locally finite support", prenominal := false, ty := PQ, pred := mapP (kk1 (C0 + 17)),
    doc := "of a map on a topological space to a set with a `0`: every point has a neighbourhood in which it is `0` outside a finite set (Mathlib `LocallyFiniteSupport`)" },
  { phrase := phrase!"of locally bounded variation on $v$", prenominal := false, ty := PQ,
    pred := close <| lamT SP (fun _ => tt) fun s => lamT PQ (fun _ => tt) fun f => kk2 (C0 + 21) f s,
    doc := "of a map from a linearly ordered set to a (pseudo)metric space and a set of its domain: of bounded variation on the part of the set between any two of its points (Mathlib `LocallyBoundedVariationOn`)" },
  { phrase := phrase!"absorbed by $v$", prenominal := false, ty := SP,
    pred := close <| lamT SP (fun _ => tt) fun a => lamT SP (fun _ => tt) fun b => k2 (C0 + 22) a b,
    doc := "of two subsets of a real normed space: the first lies in `c • A` for all scalars `c` of large norm, `A` the second (Mathlib `Absorbs ℝ A B`)" },
  { phrase := phrase!"locally closed at $v$", prenominal := false, ty := SP,
    pred := close <| lamT P (fun _ => tt) fun x => lamT SP (fun _ => tt) fun s => k2 (C0 + 27) s x,
    doc := "of a subset of a topological space and a point: near the point it is the trace of a closed set (Mathlib `IsLocallyClosedAt`)" },
  { phrase := phrase!"with a separating cover from $v$", prenominal := false, ty := SP,
    pred := close <| lamT SP (fun _ => tt) fun t => lamT SP (fun _ => tt) fun s => k2 (C0 + 30) s t,
    doc := "of two subsets of a topological space: countably many open sets whose closures miss the second cover the first (Mathlib `HasSeparatingCover`)" },
  { phrase := phrase!"with a local extremum at $v$", prenominal := false, ty := PQ,
    pred := close <| lamT P (fun _ => tt) fun x => lamT PQ (fun _ => tt) fun f => kk2 (C0 + 23) f x,
    doc := "of a map from a topological space to an ordered set and a point: a local minimum or a local maximum there (Mathlib `IsLocalExtr`)" },
  { phrase := phrase!"with a local maximum at $v$ on $v$", prenominal := false, ty := PQ,
    pred := close <| lamT P (fun _ => tt) fun x => lamT SP (fun _ => tt) fun a => lamT PQ (fun _ => tt) fun f => app (kk2 (C0 + 24) f a) x,
    doc := "of a map from a topological space to an ordered set, a point and a set: near the point, its values on the set are at most the value there (Mathlib `IsLocalMaxOn`)" },
  { phrase := phrase!"with a local minimum at $v$ on $v$", prenominal := false, ty := PQ,
    pred := close <| lamT P (fun _ => tt) fun x => lamT SP (fun _ => tt) fun a => lamT PQ (fun _ => tt) fun f => app (kk2 (C0 + 25) f a) x,
    doc := "of a map from a topological space to an ordered set, a point and a set: near the point, its values on the set are at least the value there (Mathlib `IsLocalMinOn`)" },
  { phrase := phrase!"with a local extremum at $v$ on $v$", prenominal := false, ty := PQ,
    pred := close <| lamT P (fun _ => tt) fun x => lamT SP (fun _ => tt) fun a => lamT PQ (fun _ => tt) fun f => app (kk2 (C0 + 26) f a) x,
    doc := "of a map from a topological space to an ordered set, a point and a set: a local minimum or maximum on the set there (Mathlib `IsLocalExtrOn`)" }]
-- «SegC3: notions»
def notions : List Notion := [
  { name := phrase!"multiplicative topological support of $v$", ty := PQ ⟶ SP, value := .constAt (C0 + 11) [P, Q],
    doc := "of a map on a topological space to a set with a `1`: the closure of the points where it is not `1` (Mathlib `mulTSupport`)" },
  { name := phrase!"perfect kernel of $v$", ty := SP ⟶ SP, value := .constAt (C0 + 12) [P],
    doc := "of a subset of a topological space: the intersection of its iterated derived sets, its largest perfect part when it is closed (Mathlib `CantorBendixson.perfectKernel`)" },
  { name := phrase!"set of closed points of $v$", ty := SP ⟶ SP, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 13),
    doc := "of a topological space: the points `x` with `{x}` closed (Mathlib `closedPoints`)" },
  { name := phrase!"infimum separation of $v$", ty := SP ⟶ .real, value := .constAt (C0 + 18) [P],
    doc := "of a subset of an extended (pseudo)metric space: the infimum of the distances between two distinct points of it, `0` for fewer than two points (Mathlib `Set.infsep`)" },
  { name := phrase!"left limit of $v$ at $v$", ty := PQ ⟶ P ⟶ Q, value := .constAt (C0 + 19) [P, Q],
    doc := "of a map from a linearly ordered set to a topological space and a point: its limit from the left, or its value where there is none (Mathlib `Function.leftLim`)" },
  { name := phrase!"right limit of $v$ at $v$", ty := PQ ⟶ P ⟶ Q, value := .constAt (C0 + 20) [P, Q],
    doc := "of a map from a linearly ordered set to a topological space and a point: its limit from the right, or its value where there is none (Mathlib `Function.rightLim`)" },
  { name := phrase!"variation of $v$ on $v$ from $v$ to $v$", ty := PQ ⟶ SP ⟶ P ⟶ P ⟶ .real, value := .constAt (C0 + 14) [P, Q],
    doc := "of a map from a linearly ordered set to a (pseudo)metric space, a set and two points: the variation of the map on the part of the set between them, negative when the second is below the first (Mathlib `variationOnFromTo`)" }]
-- «SegC3: notations»
def methods : List Method := []
end SegC3
#guard SegC3.K0 == SegB3.K0 + SegB3.classes.length
#guard SegC3.C0 == SegB3.C0 + SegB3.table.length

namespace SegD3
/-- The number of the first class of the segment, and of its first constant. -/
def K0 : Nat := 628
def C0 : Nat := 658
-- «SegD3: classes»
def classes : List TyCon := [
  -- (round 3: valuative relations on a commutative ring)
  { name := w!"valuative relation", lean := w!"ValuativeRel", needs := [11] }, -- K0 + 0
  { name := w!"nontrivial valuative relation", lean := w!"ValuativeRel.IsNontrivial", needs := [11, K0 + 0], prop := true }, -- K0 + 1
  { name := w!"discrete valuative relation", lean := w!"ValuativeRel.IsDiscrete", needs := [11, K0 + 0], prop := true }, -- K0 + 2
  { name := w!"valuative relation of rank at most one", lean := w!"ValuativeRel.IsRankLeOne", needs := [11, K0 + 0], prop := true }, -- K0 + 3
  { name := w!"valuative preorder", lean := w!"ValuativePreorder", needs := [11, K0 + 0, 32], prop := true }, -- K0 + 4
  { name := w!"valuative extension", lean := w!"ValuativeExtension", args := [.par 1], needs := [11, 37, K0 + 0], argNeeds := [11, K0 + 0], prop := true }, -- K0 + 5
  -- (shelves and racks, divisible groups)
  { name := w!"unital shelf", lean := w!"UnitalShelf", gives := [SegB1.K0 + 29, 1] }, -- K0 + 6
  { name := w!"abelian rack", lean := w!"Leanify.Types.IsAbelianRackType", needs := [SegB1.K0 + 30], prop := true }, -- K0 + 7
  { name := w!"divisible additive group", lean := w!"Leanify.Types.DivisibleByInt", needs := [168] }, -- K0 + 8
  { name := w!"rootable group", lean := w!"Leanify.Types.RootableByInt", needs := [4] }, -- K0 + 9
  -- (modules over a ring of the article)
  { name := w!"torsion module", lean := w!"Leanify.Types.IsTorsionModule", args := [.par 1], needs := [35], argNeeds := [10], prop := true }, -- K0 + 10
  { name := w!"Baer module", lean := w!"Leanify.Types.IsBaerModule", args := [.par 1], needs := [35], argNeeds := [10], prop := true }, -- K0 + 11
  -- (algebras and extensions over a ring or a field of the article)
  { name := w!"standard open immersion", lean := w!"Algebra.IsStandardOpenImmersion", args := [.par 1], needs := [11, 37], argNeeds := [11], prop := true }, -- K0 + 12
  { name := w!"bounded exponent", lean := w!"IsPurelyInseparable.HasExponent", args := [.par 1], needs := [10, 37], argNeeds := [11], prop := true }, -- K0 + 13
  { name := w!"differential algebra", lean := w!"DifferentialAlgebra", args := [.par 1], needs := [11, 37, SegD2.K0 + 0], argNeeds := [11, SegD2.K0 + 0], prop := true }, -- K0 + 14
  { name := w!"Liouville extension", lean := w!"IsLiouville", args := [.par 1], needs := [12, 37, SegD2.K0 + 0, K0 + 14], argNeeds := [12, SegD2.K0 + 0], prop := true }, -- K0 + 15
  { name := w!"weakly etale algebra", lean := w!"Algebra.WeaklyEtale", args := [.par 1], needs := [11, 37], argNeeds := [11], prop := true }, -- K0 + 16
  { name := w!"quadratic extension", lean := w!"Algebra.IsQuadraticExtension", args := [.par 1], needs := [10, 37], argNeeds := [12], prop := true }, -- K0 + 17
  { name := w!"separably generated", lean := w!"Algebra.IsSeparablyGenerated", args := [.par 1], needs := [12, 37], argNeeds := [12], prop := true }, -- K0 + 18
  { name := w!"transcendentally separable", lean := w!"Algebra.IsTranscendentalSeparable", args := [.par 1], needs := [12, 37], argNeeds := [12], prop := true }, -- K0 + 19
  { name := w!"totally split algebra", lean := w!"Algebra.IsFiniteSplit", args := [.par 1], needs := [11, 37], argNeeds := [11], prop := true }, -- K0 + 20
  { name := w!"epimorphic algebra", lean := w!"Algebra.IsEpi", args := [.par 1], needs := [10, 37], argNeeds := [11], prop := true }, -- K0 + 21
  { name := w!"containing the constants", lean := w!"Differential.ContainConstants", args := [.par 1], needs := [11, 37, SegD2.K0 + 0], argNeeds := [11], prop := true }, -- K0 + 22
  -- (Lie algebras over a commutative ring of the article)
  { name := w!"Engelian Lie algebra", lean := w!"Leanify.Types.IsEngelianLieAlgebra", args := [.par 1], needs := [96, 97], argNeeds := [11], prop := true } -- K0 + 23
]
-- «SegD3: constants» `(type, TeX name, Lean name, the classes it needs)`
def table : List (Ty × Codes × Codes × List Ty) := [
  (P ⟶ P ⟶ .prop, w!"#1\\le_v #2", w!"Leanify.Types.VLeOf", [cls 11, cls (K0 + 0)]), -- C0 + 0
  (P ⟶ P ⟶ .prop, w!"#1<_v #2", w!"Leanify.Types.VLtOf", [cls 11, cls (K0 + 0)]), -- C0 + 1
  (P ⟶ P ⟶ .prop, w!"#1=_v #2", w!"Leanify.Types.VEqOf", [cls 11, cls (K0 + 0)]), -- C0 + 2
  (SP ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{LeftAddCosetEquivalent}", w!"Leanify.Types.LeftAddCosetEquivalenceOf", [cls 6]), -- C0 + 3
  (SP ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{RightAddCosetEquivalent}", w!"Leanify.Types.RightAddCosetEquivalenceOf", [cls 6]), -- C0 + 4
  (.real, w!"\\operatorname{freeRank}", w!"Leanify.Types.addFreeRankOf", [cls 24]), -- C0 + 5
  (SP ⟶ .prop, w!"\\operatorname{Linear}", w!"Leanify.Types.IsLinearSetOf", [cls 169]), -- C0 + 6
  (SP ⟶ .prop, w!"\\operatorname{ProperLinear}", w!"Leanify.Types.IsProperLinearSetOf", [cls 169]), -- C0 + 7
  (SP ⟶ .prop, w!"\\operatorname{ProperSemilinear}", w!"Leanify.Types.IsProperSemilinearSetOf", [cls 169]), -- C0 + 8
  (P ⟶ .real ⟶ P, w!"\\operatorname{choose}", w!"Leanify.Types.ringChooseOf", [cls 11, cls (SegD2.K0 + 1)]), -- C0 + 9
  (P ⟶ .real ⟶ P, w!"\\operatorname{multichoose}", w!"Leanify.Types.ringMultichooseOf", [cls 11, cls (SegD2.K0 + 1)]), -- C0 + 10
  (P ⟶ Q ⟶ P, w!"\\operatorname{resolvent}", w!"Leanify.Types.resolventOf", [cls 11 Q, cls 10, clsOver 37 Q]), -- C0 + 11
  (.real ⟶ .prop, w!"\\operatorname{EnoughRootsOfUnity}", w!"Leanify.Types.HasEnoughRootsOfUnityOf", [cls 11]), -- C0 + 12
  (P ⟶ P ⟶ P, w!"\\operatorname{discr}", w!"Leanify.Types.quadAlgDiscrOf", [cls 11]), -- C0 + 13
  (P ⟶ P ⟶ POL, w!"\\operatorname{basisDivisor}", w!"Leanify.Types.basisDivisorOf", [cls 12]), -- C0 + 14
  (SP ⟶ .prop, w!"\\operatorname{AlgebraicIndependent}", w!"Leanify.Types.IsAlgIndepSetOver", [cls 11 Q, cls 11, clsOver 37 Q]), -- C0 + 15
  (.real, w!"\\operatorname{derivedLength}", w!"Leanify.Types.lieDerivedLengthOf", [cls 11 Q, cls 96, clsOver 97 Q]), -- C0 + 16
  (P ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{SkewPrimitive}", w!"Leanify.Types.IsSkewPrimitiveOver", [cls 11 Q, cls 24, clsOver 35 Q, clsOver 235 Q]), -- C0 + 17
  (.prop, w!"\\operatorname{IsotypicOfType}", w!"Leanify.Types.IsIsotypicOfTypeOf",
    [cls 10 (.par 2), cls 24, clsOver 35 (.par 2), cls 24 Q, clsOver 35 (.par 2) Q]), -- C0 + 18
  -- (a property of a type is no class that a constant asks for: `0` where it fails)
  (.real, w!"\\operatorname{exponent}", w!"Leanify.Types.pinsExponentOf", [cls 11 Q, cls 10, clsOver 37 Q]), -- C0 + 19
  (P ⟶ .real, w!"\\operatorname{elemExponent}", w!"Leanify.Types.pinsElemExponentOf", [cls 12 Q, cls 12, clsOver 37 Q]), -- C0 + 20
  (.real, w!"\\operatorname{reldim}", w!"Leanify.Types.stdSmoothRelDimOf", [cls 11 Q, cls 11, clsOver 37 Q]), -- C0 + 21
  (P ⟶ P ⟶ .prop, w!"\\operatorname{SameRay}", w!"Leanify.Types.SameRayReal", [cls 24, clsOver 35 .real]) -- C0 + 22
]
-- «SegD3: nouns of types»
def kinds : List Noun := [
  kind phrase!"unital shelf" phrase!"unital shelves" [K0 + 6] "a shelf with an element `1` with `1 ◃ x = x = x ◃ 1` (Mathlib `UnitalShelf`)",
  kind phrase!"abelian rack" phrase!"abelian racks" [SegB1.K0 + 30, K0 + 7] "a rack in which `(x ◃ y) ◃ (z ◃ w) = (x ◃ z) ◃ (y ◃ w)` (the mediality axiom; Mathlib `Rack.IsAbelian`)",
  kind phrase!"medial rack" phrase!"medial racks" [SegB1.K0 + 30, K0 + 7] "as `abelian rack` (Mathlib `Rack.IsAbelian`)",
  kind phrase!"divisible additive group" phrase!"divisible additive groups" [168, K0 + 8] "an additive group in which every element has an `n`-th part for every integer `n ≠ 0`, with a choice of it (Mathlib `DivisibleBy G ℤ`)",
  kind phrase!"divisible additive abelian group" phrase!"divisible additive abelian groups" [24, K0 + 8] "(Mathlib `AddCommGroup G`, `DivisibleBy G ℤ`)",
  kind phrase!"rootable group" phrase!"rootable groups" [4, K0 + 9] "a group in which every element has an `n`-th root for every integer `n ≠ 0`, with a choice of it (Mathlib `RootableBy G ℤ`)",
  kind phrase!"rootable abelian group" phrase!"rootable abelian groups" [5, K0 + 9] "(Mathlib `CommGroup G`, `RootableBy G ℤ`)",
  kindOver phrase!"torsion module" phrase!"torsion modules" [cls 24, clsOver 35 Q, clsOver (K0 + 10) Q] "over a ring `R` of the article: a module in which some non-zero-divisor of `R` kills each element (Mathlib `Module.IsTorsion R M`)",
  { kindOf phrase!"standard open immersion" phrase!"standard open immersions" [cls 11, clsOver 37 Q, clsOver (K0 + 12) Q] "of a commutative ring `R` of the article: a commutative algebra over `R` that is a localization of `R` away from one element (Mathlib `Algebra.IsStandardOpenImmersion R S`)" with arg := some ([w!"of", w!"over"], .kind 1, .tt) },
  kindOver phrase!"differential algebra" phrase!"differential algebras" [cls 11, cls (SegD2.K0 + 0), clsOver 37 Q, clsOver (K0 + 14) Q] "over a differential ring `A` of the article: a commutative algebra with a derivation that commutes with the map from `A` (Mathlib `DifferentialAlgebra A B`)",
  { kindOf phrase!"liouville extension" phrase!"liouville extensions" [cls 12, cls (SegD2.K0 + 0), clsOver 37 Q, clsOver (K0 + 14) Q, clsOver (K0 + 15) Q] "of a differential field `F` of the article: a differential field extension in which every element of `F` that is a sum of logarithmic derivatives and a derivative over the extension is one over `F` (Mathlib `IsLiouville F K`)" with arg := some ([w!"of", w!"over"], .kind 1, .tt) },
  { kindOf phrase!"quadratic extension" phrase!"quadratic extensions" [cls 12, clsOver 37 Q, clsOver (K0 + 17) Q] "of a field `K` of the article: an extension of degree two (Mathlib `Algebra.IsQuadraticExtension K L`)" with arg := some ([w!"of", w!"over"], .kind 1, .tt) },
  { kindOf phrase!"valuative extension" phrase!"valuative extensions" [cls 11, cls (K0 + 0), clsOver 37 Q, clsOver (K0 + 5) Q] "of a commutative ring `A` of the article with a valuative relation: a commutative algebra with a valuative relation that induces the one of `A` (Mathlib `ValuativeExtension A B`)" with arg := some ([w!"of", w!"over"], .kind 1, .tt) }
]
-- «SegD3: modifiers of nouns of types»
def kindMods : List Modifier := [
  -- (the longer phrase first: of two modifiers that begin alike, the first that fits is read)
  { phrase := phrase!"with a valuative relation of rank at most one", prenominal := false, ty := .kind 0,
    pred := .lam (.kind 0) .tt (Tm.mkAnd (.inst (cls (K0 + 0))) (.inst (cls (K0 + 3)))),
    doc := "of a commutative ring: its value group with zero embeds into the nonnegative reals (Mathlib `ValuativeRel.IsRankLeOne R`)" },
  { phrase := phrase!"with a valuative relation", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 0))),
    doc := "of a commutative ring: with a relation `x ≤ᵥ y` that stands for an equivalence class of valuations (Mathlib `ValuativeRel R`)" },
  { phrase := phrase!"with a nontrivial valuative relation", prenominal := false, ty := .kind 0,
    pred := .lam (.kind 0) .tt (Tm.mkAnd (.inst (cls (K0 + 0))) (.inst (cls (K0 + 1)))),
    doc := "of a commutative ring: its value group with zero has an element other than `0` and `1` (Mathlib `ValuativeRel.IsNontrivial R`)" },
  { phrase := phrase!"with a discrete valuative relation", prenominal := false, ty := .kind 0,
    pred := .lam (.kind 0) .tt (Tm.mkAnd (.inst (cls (K0 + 0))) (.inst (cls (K0 + 2)))),
    doc := "of a commutative ring: its value group with zero has a largest element below `1` (Mathlib `ValuativeRel.IsDiscrete R`)" },
  { phrase := phrase!"with a valuative preorder", prenominal := false, ty := .kind 0,
    pred := .lam (.kind 0) .tt (Tm.mkAnd (.inst (cls (K0 + 0))) (Tm.mkAnd (.inst (cls 32)) (.inst (cls (K0 + 4))))),
    doc := "of a commutative ring: a valuative relation and a preorder that agree, `x ≤ᵥ y ↔ x ≤ y` (Mathlib `ValuativePreorder R`)" },
  { phrase := phrase!"baer", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 11) Q)),
    doc := "of a module over a ring, `Baer`: every linear map from an ideal of the ring extends to the ring (Baer's criterion; Mathlib `Module.Baer R M`)" },
  { phrase := phrase!"of bounded exponent", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 13) Q)),
    doc := "of an algebra over a commutative ring `K`: some `e` has `a ^ (q ^ e)` in `K` for all `a`, `q` the exponential characteristic (Mathlib `IsPurelyInseparable.HasExponent K L`)" },
  { phrase := phrase!"weakly etale", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 16) Q)),
    doc := "of a commutative algebra, also `weakly étale`: flat, and so is its multiplication map (Mathlib `Algebra.WeaklyEtale R S`)" },
  { phrase := phrase!"weakly étale", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 16) Q)),
    doc := "as `weakly etale`" },
  { phrase := phrase!"separably generated", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 18) Q)),
    doc := "of an extension of fields: separable over the field generated by some transcendence basis (Mathlib `Algebra.IsSeparablyGenerated K L`)" },
  { phrase := phrase!"transcendentally separable", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 19) Q)),
    doc := "of an extension of fields: every subextension essentially of finite type is separably generated (Mathlib `Algebra.IsTranscendentalSeparable K L`)" },
  { phrase := phrase!"totally split", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 20) Q)),
    doc := "of a commutative algebra over `R`: isomorphic to a finite product `Rⁿ` (Mathlib `Algebra.IsFiniteSplit R S`)" },
  { phrase := phrase!"epimorphic", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 21) Q)),
    doc := "of an algebra over a commutative ring: the multiplication `A ⊗ A → A` is injective, the map from the ring is an epimorphism (Mathlib `Algebra.IsEpi R A`)" },
  { phrase := phrase!"with the constants of the base", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 22) Q)),
    doc := "of a commutative algebra with a derivation: every element with derivative `0` comes from the base ring (Mathlib `Differential.ContainConstants A B`)" },
  kindNum phrase!"with enough roots of unity of order $v$" (.app (.constAt (C0 + 12) [P]) (.loc 1))
    "of a commutative ring or a field: it has a primitive `n`-th root of unity, and its `n`-th roots of unity form a cyclic group (Mathlib `HasEnoughRootsOfUnity R n`, `n` a natural number)",
  kindRel phrase!"isotypic of type $v$" (C0 + 18) "of two modules over the same ring: every simple submodule of the first is isomorphic to the second (Mathlib `IsIsotypicOfType R M S`)" true,
  { phrase := phrase!"engelian", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 23) Q)),
    doc := "of a Lie algebra over a commutative ring, `Engelian`: every Lie module over it on which its elements act nilpotently is nilpotent (Mathlib `LieAlgebra.IsEngelian R L`)" }
]
-- «SegD3: nouns»
def nouns : List Noun := [
  subsetNoun phrase!"linear set" phrase!"linear sets" (k1 (C0 + 6)) "of an additive commutative monoid: a translate `a + ⟨S⟩` of the submonoid generated by a finite set (Mathlib `IsLinearSet`)",
  subsetNoun phrase!"proper linear set" phrase!"proper linear sets" (k1 (C0 + 7)) "of an additive commutative monoid: a linear set `a + ⟨S⟩` with `S` linearly independent over `ℕ` (Mathlib `IsProperLinearSet`)",
  subsetNoun phrase!"proper semilinear set" phrase!"proper semilinear sets" (k1 (C0 + 8)) "of an additive commutative monoid: a finite union of proper linear sets (Mathlib `IsProperSemilinearSet`)"
]
-- «SegD3: modifiers»
def mods : List Modifier := [
  { phrase := phrase!"valuatively at most $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun y => lamT P (fun _ => tt) fun x => k2 (C0 + 0) x y,
    doc := "of two elements of a commutative ring with a valuative relation: `x ≤ᵥ y` (Mathlib `ValuativeRel.vle`)" },
  { phrase := phrase!"valuatively less than $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun y => lamT P (fun _ => tt) fun x => k2 (C0 + 1) x y,
    doc := "of two elements of a commutative ring with a valuative relation: `x <ᵥ y`, not `y ≤ᵥ x` (Mathlib `ValuativeRel.vlt`)" },
  { phrase := phrase!"valuatively equal to $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun y => lamT P (fun _ => tt) fun x => k2 (C0 + 2) x y,
    doc := "of two elements of a commutative ring with a valuative relation: `x =ᵥ y`, each valuatively at most the other (Mathlib `ValuativeRel.veq`)" },
  { phrase := phrase!"left coset equivalent to $v$ modulo $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun b => lamT SP (fun _ => tt) fun s => lamT P (fun _ => tt) fun a => app (k2 (C0 + 3) s a) b,
    doc := "of two elements and a subset of a set with an addition: `a + s = b + s` (Mathlib `LeftAddCosetEquivalence s a b`)" },
  { phrase := phrase!"right coset equivalent to $v$ modulo $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun b => lamT SP (fun _ => tt) fun s => lamT P (fun _ => tt) fun a => app (k2 (C0 + 4) s a) b,
    doc := "of two elements and a subset of a set with an addition: `s + a = s + b` (Mathlib `RightAddCosetEquivalence s a b`)" },
  { phrase := phrase!"skew-primitive with respect to $v$ and $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun g => lamT P (fun _ => tt) fun h => lamT P (fun _ => tt) fun a => app (kk2 (C0 + 17) g h) a,
    doc := "of three elements `a`, `g`, `h` of a coalgebra over a commutative ring: `ε a = 0` and `Δ a = g ⊗ a + a ⊗ h` (Mathlib `Coalgebra.IsSkewPrimitiveElem R g h a`)" },
  { phrase := phrase!"on the same ray as $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun y => lamT P (fun _ => tt) fun x => k2 (C0 + 22) x y,
    doc := "of two vectors of a real vector space: one of them is `0`, or each is a positive multiple of the other (Mathlib `SameRay ℝ x y`)" },
  { phrase := phrase!"algebraically independent over $v$", prenominal := false, ty := SP,
    pred := close <| lamT SQ (fun _ => tt) fun _ => lamT SP (fun _ => tt) fun s => app (lift (.constAt (C0 + 15) [P, Q])) s,
    doc := "of a subset of a commutative algebra: no nonzero polynomial over the ring vanishes on distinct elements of it (Mathlib `AlgebraicIndepOn R id s`)" }
]
-- «SegD3: notions»
def notions : List Notion := [
  { name := phrase!"free rank of $v$", ty := SP ⟶ .real, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 5),
    doc := "of a finitely generated additive abelian group: the rank of its quotient by the torsion subgroup, `0` where the group is not finitely generated (Mathlib `AddCommGroup.freeRank`)" },
  { name := phrase!"binomial coefficient of $v$ and $v$", ty := P ⟶ .real ⟶ P, value := .constAt (C0 + 9) [P],
    doc := "of an element `r` of a binomial ring and a natural number `n`: `r (r - 1) ⋯ (r - n + 1) / n!` (Mathlib `Ring.choose r n`)" },
  { name := phrase!"multichoose of $v$ and $v$", ty := P ⟶ .real ⟶ P, value := .constAt (C0 + 10) [P],
    doc := "of an element `r` of a binomial ring and a natural number `n`: `r (r + 1) ⋯ (r + n - 1) / n!` (Mathlib `Ring.multichoose r n`)" },
  { name := phrase!"resolvent of $v$ at $v$", ty := P ⟶ Q ⟶ P, value := .constAt (C0 + 11) [P, Q],
    doc := "of an element `a` of an algebra and a scalar `r`: the inverse of `r - a`, `0` where `r - a` is not a unit (Mathlib `resolvent a r`)" },
  { name := phrase!"discriminant of the quadratic algebra with parameters $v$ and $v$", ty := P ⟶ P ⟶ P, value := .constAt (C0 + 13) [P],
    doc := "of two elements `a`, `b` of a commutative ring: `b² + 4a`, the discriminant of `R[X]/(X² - bX - a)` (Mathlib `QuadraticAlgebra.discr a b`)" },
  { name := phrase!"lagrange basis divisor of $v$ and $v$", ty := P ⟶ P ⟶ POL, value := .constAt (C0 + 14) [P],
    doc := "of two elements `x`, `y` of a field: the polynomial `(X - y) / (x - y)`, `0` where `x = y` (Mathlib `Lagrange.basisDivisor x y`)" },
  { name := phrase!"purely inseparable exponent of $v$ over $v$", ty := SP ⟶ SQ ⟶ .real,
    value := close <| lamT SP (fun _ => tt) fun _ => lamT SQ (fun _ => tt) fun _ => lift (.constAt (C0 + 19) [P, Q]),
    doc := "of an algebra over a commutative ring `K` of bounded exponent: the least `e` with `a ^ (q ^ e)` in `K` for all `a`, `q` the exponential characteristic, `0` where there is none (Mathlib `IsPurelyInseparable.exponent K L`)" },
  { name := phrase!"purely inseparable exponent of the element $v$ over $v$", ty := P ⟶ SQ ⟶ .real,
    value := close <| lamT P (fun _ => tt) fun a => lamT SQ (fun _ => tt) fun _ => app (lift (.constAt (C0 + 20) [P, Q])) a,
    doc := "of an element `a` of a purely inseparable extension of a field `K`: the least `e` with `a ^ (q ^ e)` in `K`, `q` the exponential characteristic, `0` where the extension is not purely inseparable (Mathlib `IsPurelyInseparable.elemExponent K a`)" },
  { name := phrase!"relative dimension of $v$ over $v$", ty := SP ⟶ SQ ⟶ .real,
    value := close <| lamT SP (fun _ => tt) fun _ => lamT SQ (fun _ => tt) fun _ => lift (.constAt (C0 + 21) [P, Q]),
    doc := "of a standard smooth algebra over a commutative ring: the number of variables minus the number of relations of a chosen submersive presentation, `0` where it is not standard smooth (Mathlib `Algebra.IsStandardSmooth.relativeDimension R S`)" },
  { name := phrase!"derived length of $v$", ty := SP ⟶ .real, value := close <| lamT SP (fun _ => tt) fun _ => kk (C0 + 16),
    doc := "of a Lie algebra over a commutative ring: the least `k` for which the `k`-th derived ideal is `0`, `0` where there is none (Mathlib `LieAlgebra.derivedLength R L`)" }
]
-- «SegD3: notations»
def methods : List Method := []
end SegD3
#guard SegD3.K0 == SegC3.K0 + SegC3.classes.length
#guard SegD3.C0 == SegC3.C0 + SegC3.table.length

namespace SegE3
/-- The number of the first class of the segment, and of its first constant. -/
def K0 : Nat := 652
def C0 : Nat := 681
-- «SegE3: classes»
def classes : List TyCon := []
-- «SegE3: constants» `(type, TeX name, Lean name, the classes it needs)`
def table : List (Ty × Codes × Codes × List Ty) := [
  -- (simple graphs on a type of the article)
  (GR ⟶ SP ⟶ .real ⟶ .prop, w!"\\operatorname{CliqueFreeOn}", w!"Leanify.Types.CliqueFreeOnOf", []),        -- C0 + 0
  (GR ⟶ SP ⟶ .real ⟶ .prop, w!"\\operatorname{IndepSetFreeOn}", w!"Leanify.Types.IndepSetFreeOnOf", []),    -- C0 + 1
  (GR ⟶ .real ⟶ .prop, w!"\\operatorname{IndepSetFree}", w!"Leanify.Types.IndepSetFreeOf", []),             -- C0 + 2
  (GR ⟶ .prop, w!"\\operatorname{IsCycles}", w!"Leanify.Types.IsCyclesOf", []),                               -- C0 + 3
  (GR ⟶ .prop, w!"\\operatorname{MatchingFree}", w!"Leanify.Types.IsMatchingFreeOf", []),                     -- C0 + 4
  (GR ⟶ SP ⟶ .prop, w!"\\operatorname{TutteViolator}", w!"Leanify.Types.IsTutteViolatorOf", []),             -- C0 + 5
  (GR ⟶ GR ⟶ .prop, w!"\\operatorname{Alternating}", w!"Leanify.Types.IsAlternatingOf", []),                 -- C0 + 6
  (GR ⟶ .real ⟶ .prop, w!"\\operatorname{Partitionable}", w!"Leanify.Types.PartitionableOf", []),           -- C0 + 7
  (GR ⟶ GR ⟶ .prop, w!"\\trianglelefteq", w!"Leanify.Types.IsIndContainedIn", []),                           -- C0 + 8
  (GR ⟶ GR ⟶ GR, w!"\\operatorname{killCopies}", w!"Leanify.Types.killCopiesOf", []),                -- C0 + 9
  (GR ⟶ GR ⟶ .real, w!"\\operatorname{copyCount}", w!"Leanify.Types.copyCountOf", [cls 182]),       -- C0 + 10
  (GR ⟶ GR ⟶ .real, w!"\\operatorname{labelledCopyCount}", w!"Leanify.Types.labelledCopyCountOf", [cls 182]), -- C0 + 11
  (GR ⟶ P ⟶ P ⟶ GR, w!"\\operatorname{replaceVertex}", w!"Leanify.Types.replaceVertexOf", []),             -- C0 + 12
  (.real ⟶ GR ⟶ .real, w!"\\operatorname{ex}", w!"Leanify.Types.extremalNumberOf", []),                     -- C0 + 13
  (GR ⟶ .real, w!"\\operatorname{turanDensity}", w!"Leanify.Types.turanDensityOf", []),                      -- C0 + 14
  (GR ⟶ .real ⟶ .prop, w!"\\operatorname{TuranMaximal}", w!"Leanify.Types.IsTuranMaximalOf", [cls 182]),   -- C0 + 15
  (GR ⟶ .real ⟶ .prop, w!"\\operatorname{FarFromTriangleFree}", w!"Leanify.Types.FarFromTriangleFreeOf", [cls 182]), -- C0 + 16
  (GR ⟶ SP ⟶ .prop, w!"\\operatorname{MaximumClique}", w!"Leanify.Types.IsMaximumCliqueOf", [cls 182]),     -- C0 + 17
  (GR ⟶ SP ⟶ .prop, w!"\\operatorname{MaximumIndepSet}", w!"Leanify.Types.IsMaximumIndepSetOf", [cls 182]), -- C0 + 18
  -- (square matrices over a ring, indexed by a finite index set)
  (MAT ⟶ (Q ⟶ .real) ⟶ .prop, w!"\\operatorname{BlockTriangular}", w!"Leanify.Types.IsBlockTriangularMat", [cls 10]), -- C0 + 19
  (MAT ⟶ Q ⟶ (Q ⟶ P) ⟶ MAT, w!"\\operatorname{updateRow}", w!"Leanify.Types.updateRowOf", [cls 183 Q]),    -- C0 + 20
  (MAT ⟶ Q ⟶ (Q ⟶ P) ⟶ MAT, w!"\\operatorname{updateCol}", w!"Leanify.Types.updateColOf", [cls 183 Q]),    -- C0 + 21
  ((Q ⟶ P) ⟶ (Q ⟶ P) ⟶ MAT, w!"\\operatorname{vecMulVec}", w!"Leanify.Types.vecMulVecOf", [cls 10]),       -- C0 + 22
  (MAT ⟶ MAT ⟶ .prop, w!"\\operatorname{RowEquivalent}", w!"Leanify.Types.RowEquivalentMat", [cls 11, cls 182 Q, cls 183 Q]), -- C0 + 23
  (Q ⟶ P ⟶ MAT, w!"\\operatorname{rowScale}", w!"Leanify.Types.rowScaleOf", [cls 10, cls 183 Q]),          -- C0 + 24
  (MAT ⟶ SP ⟶ .prop, w!"\\operatorname{EntriesIn}", w!"Leanify.Types.HasEntriesInMat", []),                 -- C0 + 25
  (MAT ⟶ MAT ⟶ .prop, w!"\\operatorname{SkewAdjoint}", w!"Leanify.Types.IsSkewAdjointMat", [cls 11, cls 182 Q]), -- C0 + 26
  (MAT ⟶ MAT ⟶ MAT ⟶ MAT ⟶ .prop, w!"\\operatorname{AdjointPair}", w!"Leanify.Types.IsAdjointPairMat", [cls 11, cls 182 Q]), -- C0 + 27
  -- (polynomials over a ring)
  (.real ⟶ POL, w!"\\operatorname{cyclotomic}'", w!"Leanify.Types.cyclotomicPrimOf", [cls 11, cls 48]),    -- C0 + 28
  (POL ⟶ .real ⟶ POL, w!"\\operatorname{hilbertPoly}", w!"Leanify.Types.hilbertPolyOf", [cls 12]),         -- C0 + 29
  (POL ⟶ P ⟶ P, w!"\\operatorname{newtonMap}", w!"Leanify.Types.newtonMapOf", [cls 11]),                    -- C0 + 30
  (POL ⟶ .real ⟶ .prop, w!"\\operatorname{HasSeparableContraction}", w!"Leanify.Types.HasSeparableContractionPoly", [cls 11]), -- C0 + 31
  (P ⟶ P ⟶ P ⟶ .real ⟶ .real ⟶ .real ⟶ POL, w!"\\operatorname{trinomial}", w!"Leanify.Types.trinomialOf", [cls 10]), -- C0 + 32
  (.real ⟶ .real ⟶ POL, w!"\\operatorname{preHilbertPoly}", w!"Leanify.Types.preHilbertPolyOf", [cls 12]),  -- C0 + 33
  -- (more of graphs and of matrices with an ordered index set)
  (GR ⟶ GR ⟶ .prop, w!"\\operatorname{ExtremalFree}", w!"Leanify.Types.IsExtremalFreeOf", [cls 182]),        -- C0 + 34
  (MAT ⟶ .prop, w!"\\operatorname{TotallyNonneg}", w!"Leanify.Types.IsTotallyNonnegMat", [cls 11, cls 33, cls 33 Q]), -- C0 + 35
  (MAT ⟶ .prop, w!"\\operatorname{RowEchelon}", w!"Leanify.Types.IsRowEchelonMat", [cls 10, cls 31 Q]),        -- C0 + 36
  (MAT ⟶ .prop, w!"\\operatorname{ReducedRowEchelon}", w!"Leanify.Types.IsReducedRowEchelonMat", [cls 10, cls 31 Q]), -- C0 + 37
  (cls 180 Q ⟶ P ⟶ P, w!"\\operatorname{smeval}", w!"Leanify.Types.smevalOf", [cls 11 Q, cls 10, clsOver 37 Q]),   -- C0 + 38
  ((Q ⟶ P) ⟶ MAT, w!"\\operatorname{circulant}", w!"Leanify.Types.circulantOf", [cls 9 Q])]                  -- C0 + 39
-- «SegE3: nouns of types»
def kinds : List Noun := [
  kind phrase!"finite totally ordered index set" phrase!"finite totally ordered index sets" [182, 183, 34] "a finite type with decidable equality and a linear order, to index the rows and columns of matrices in an order (Mathlib `Fintype`, `DecidableEq`, `LinearOrder`)",
  kind phrase!"finite additive index group" phrase!"finite additive index groups" [182, 183, 24] "a finite additive abelian group with decidable equality, to index the rows and columns of circulant matrices (Mathlib `Fintype`, `DecidableEq`, `AddCommGroup`)"]
-- «SegE3: modifiers of nouns of types»
def kindMods : List Modifier := []
-- «SegE3: nouns»
def nouns : List Noun := [
  { sing := phrase!"tutte violator", plural := phrase!"tutte violators", ty := SP, pred := close (lamT SP (fun _ => tt) fun _ => tt), needsArg := true,
    arg := some ([w!"of", w!"for"], GR, close <| lamT GR (fun _ => tt) fun g => lamT SP (fun _ => tt) fun a => k2 (C0 + 5) g a),
    doc := "of a simple graph: a set of vertices whose removal leaves more odd components than it has elements, so that the graph has no perfect matching (Mathlib `SimpleGraph.IsTutteViolator`)" },
  { sing := phrase!"maximum clique", plural := phrase!"maximum cliques", ty := SP, pred := close (lamT SP (fun _ => tt) fun _ => tt), needsArg := true,
    arg := some ([w!"in", w!"of"], GR, close <| lamT GR (fun _ => tt) fun g => lamT SP (fun _ => tt) fun a => k2 (C0 + 17) g a),
    doc := "of a simple graph on a finite type: a clique with as many vertices as any clique (Mathlib `SimpleGraph.IsMaximumClique`, of a finite set)" },
  { sing := phrase!"maximum independent set", plural := phrase!"maximum independent sets", ty := SP, pred := close (lamT SP (fun _ => tt) fun _ => tt), needsArg := true,
    arg := some ([w!"in", w!"of"], GR, close <| lamT GR (fun _ => tt) fun g => lamT SP (fun _ => tt) fun a => k2 (C0 + 18) g a),
    doc := "of a simple graph on a finite type: an independent set with as many vertices as any independent set (Mathlib `SimpleGraph.IsMaximumIndepSet`, of a finite set)" }]
-- «SegE3: modifiers»
def mods : List Modifier := [
  { phrase := phrase!"$v$-clique-free on $v$", prenominal := false, ty := GR,
    pred := close <| lamT .real (fun _ => tt) fun n => lamT SP (fun _ => tt) fun s => lamT GR (fun _ => tt) fun g => app2 (k1 (C0 + 0) g) s n,
    doc := "of a simple graph, a set of vertices and a natural number `n`: no `n` vertices of the set form a clique (Mathlib `SimpleGraph.CliqueFreeOn`)" },
  { phrase := phrase!"$v$-independent-set-free on $v$", prenominal := false, ty := GR,
    pred := close <| lamT .real (fun _ => tt) fun n => lamT SP (fun _ => tt) fun s => lamT GR (fun _ => tt) fun g => app2 (k1 (C0 + 1) g) s n,
    doc := "of a simple graph, a set of vertices and a natural number `n`: no `n` vertices of the set form an independent set (Mathlib `SimpleGraph.IndepSetFreeOn`)" },
  { phrase := phrase!"$v$-independent-set-free", prenominal := true, ty := GR,
    pred := close <| lamT .real (fun _ => tt) fun n => lamT GR (fun _ => tt) fun g => k2 (C0 + 2) g n,
    doc := "of a simple graph and a natural number `n`: no `n` vertices form an independent set (Mathlib `SimpleGraph.IndepSetFree`)" },
  { phrase := phrase!"made of cycles", prenominal := false, ty := GR,
    pred := close <| lamT GR (fun _ => tt) (k1 (C0 + 3)),
    doc := "of a simple graph: every vertex with a neighbour has exactly two neighbours, so that the graph is a disjoint union of cycles and isolated vertices (Mathlib `SimpleGraph.IsCycles`)" },
  { phrase := phrase!"matching-free", prenominal := true, ty := GR,
    pred := close <| lamT GR (fun _ => tt) (k1 (C0 + 4)),
    doc := "of a simple graph: it has no perfect matching (Mathlib `SimpleGraph.IsMatchingFree`)" },
  { phrase := phrase!"alternating with respect to $v$", prenominal := false, ty := GR,
    pred := close <| lamT GR (fun _ => tt) fun h => lamT GR (fun _ => tt) fun g => k2 (C0 + 6) g h,
    doc := "of two simple graphs on the same type: of two edges of the first at a vertex, exactly one is an edge of the second (Mathlib `SimpleGraph.IsAlternating`)" },
  { phrase := phrase!"$v$-partitionable", prenominal := true, ty := GR,
    pred := close <| lamT .real (fun _ => tt) fun n => lamT GR (fun _ => tt) fun g => k2 (C0 + 7) g n,
    doc := "of a simple graph and a natural number `n`: its vertices are the union of at most `n` independent sets (Mathlib `SimpleGraph.Partitionable`)" },
  { phrase := phrase!"induced-embeddable in $v$", prenominal := false, ty := GR,
    pred := close <| lamT GR (fun _ => tt) fun g => lamT GR (fun _ => tt) fun h => k2 (C0 + 8) h g,
    doc := "of two simple graphs on the same type: the second contains an induced copy of the first (Mathlib `SimpleGraph.IsIndContained`, `H ⊴ G`)" },
  { phrase := phrase!"$v$-turán-maximal", prenominal := true, ty := GR,
    pred := close <| lamT .real (fun _ => tt) fun r => lamT GR (fun _ => tt) fun g => k2 (C0 + 15) g r,
    doc := "of a simple graph on a finite type and a natural number `r`: it is `(r+1)`-clique-free and has as many edges as any `(r+1)`-clique-free graph on its vertices (Mathlib `SimpleGraph.IsTuranMaximal`)" },
  { phrase := phrase!"$v$-far from triangle-free", prenominal := false, ty := GR,
    pred := close <| lamT .real (fun _ => tt) fun e => lamT GR (fun _ => tt) fun g => k2 (C0 + 16) g e,
    doc := "of a simple graph on a finite type and a real number `ε`: at least `ε n^2` edges must be removed to make it triangle-free, `n` the number of vertices (Mathlib `SimpleGraph.FarFromTriangleFree`)" },
  { phrase := phrase!"block triangular with respect to $v$", prenominal := false, ty := MAT,
    pred := close <| lamT (Q ⟶ .real) (fun _ => tt) fun b => lamT MAT (fun _ => tt) fun a => app2 (lift (.constAt (C0 + 19) [P, Q])) a b,
    doc := "of a square matrix and a map `b` of its indices into the real numbers: the entry in row `i` and column `j` is `0` where `b j < b i` (Mathlib `Matrix.BlockTriangular`)" },
  { phrase := phrase!"row equivalent to $v$", prenominal := false, ty := MAT,
    pred := close <| lamT MAT (fun _ => tt) fun b => lamT MAT (fun _ => tt) fun a => app2 (lift (.constAt (C0 + 23) [P, Q])) a b,
    doc := "of two square matrices over a commutative ring: the second is an invertible matrix times the first (Mathlib `Matrix.RowEquivalent`)" },
  { phrase := phrase!"with entries in $v$", prenominal := false, ty := MAT,
    pred := close <| lamT SP (fun _ => tt) fun s => lamT MAT (fun _ => tt) fun a => app2 (lift (.constAt (C0 + 25) [P, Q])) a s,
    doc := "of a square matrix and a set of elements of the ring: every entry is in the set (Mathlib `Set.matrix`)" },
  { phrase := phrase!"skew-adjoint with respect to $v$", prenominal := false, ty := MAT,
    pred := close <| lamT MAT (fun _ => tt) fun j => lamT MAT (fun _ => tt) fun a => app2 (lift (.constAt (C0 + 26) [P, Q])) j a,
    doc := "of two square matrices `A` and `J` over a commutative ring: `Aᵀ J = J (-A)` (Mathlib `Matrix.IsSkewAdjoint J A`)" },
  { phrase := phrase!"adjoint to $v$ with respect to $v$ and $v$", prenominal := false, ty := MAT,
    pred := close <| lamT MAT (fun _ => tt) fun b => lamT MAT (fun _ => tt) fun j => lamT MAT (fun _ => tt) fun j' => lamT MAT (fun _ => tt) fun a =>
      app2 (app2 (lift (.constAt (C0 + 27) [P, Q])) j j') a b,
    doc := "of square matrices `A`, `A'`, `J`, `J'` over a commutative ring: `Aᵀ J' = J A'` (Mathlib `Matrix.IsAdjointPair J J' A A'`)" },
  { phrase := phrase!"extremal among $v$-free graphs", prenominal := false, ty := GR,
    pred := close <| lamT GR (fun _ => tt) fun h => lamT GR (fun _ => tt) fun g => k2 (C0 + 34) g h,
    doc := "of two simple graphs `G` and `H` on a finite type: `G` is `H`-free and has as many edges as any `H`-free graph on its vertices (Mathlib `SimpleGraph.IsExtremal G H.Free`)" },
  { phrase := phrase!"totally nonnegative", prenominal := true, ty := MAT,
    pred := close <| lamT MAT (fun _ => tt) (fun a => app (lift (.constAt (C0 + 35) [P, Q])) a),
    doc := "of a square matrix over an ordered commutative ring, indexed by an ordered set: every minor with increasing rows and columns is nonnegative (Mathlib `Matrix.IsTotallyNonneg`)" },
  { phrase := phrase!"in row echelon form", prenominal := false, ty := MAT,
    pred := close <| lamT MAT (fun _ => tt) (fun a => app (lift (.constAt (C0 + 36) [P, Q])) a),
    doc := "of a square matrix indexed by an ordered set: below the first nonzero entry of a row, and left of it, the entries of the later rows are `0` (Mathlib `Matrix.IsRowEchelon`)" },
  { phrase := phrase!"in reduced row echelon form", prenominal := false, ty := MAT,
    pred := close <| lamT MAT (fun _ => tt) (fun a => app (lift (.constAt (C0 + 37) [P, Q])) a),
    doc := "of a square matrix indexed by an ordered set: in row echelon form, every leading entry `1` and the only nonzero entry of its column (Mathlib `Matrix.IsReducedRowEchelon`)" },
  { phrase := phrase!"with a separable contraction for exponent $v$", prenominal := false, ty := POL,
    pred := close <| lamT .real (fun _ => tt) fun q => lamT POL (fun _ => tt) fun f => k2 (C0 + 31) f q,
    doc := "of a polynomial over a commutative ring and a natural number `q`: it is `g(X^{q^m})` for a separable polynomial `g` and some `m` (Mathlib `Polynomial.HasSeparableContraction`)" }]
-- «SegE3: notions»
def notions : List Notion := [
  { name := phrase!"graph obtained from $v$ by killing the copies of $v$", ty := GR ⟶ GR ⟶ GR,
    value := .constAt (C0 + 9) [P],
    doc := "of two simple graphs on the same type: a subgraph of the first with no copy of the second, obtained by removing an edge from every copy (Mathlib `SimpleGraph.killCopies`)" },
  { name := phrase!"copy count of $v$ in $v$", ty := GR ⟶ GR ⟶ .real,
    value := close <| lamT GR (fun _ => tt) fun h => lamT GR (fun _ => tt) fun g => k2 (C0 + 10) g h,
    doc := "of a simple graph in a simple graph on the same finite type: the number of subgraphs of the second isomorphic to the first (Mathlib `SimpleGraph.copyCount`)" },
  { name := phrase!"labelled copy count of $v$ in $v$", ty := GR ⟶ GR ⟶ .real,
    value := close <| lamT GR (fun _ => tt) fun h => lamT GR (fun _ => tt) fun g => k2 (C0 + 11) g h,
    doc := "of a simple graph in a simple graph on the same finite type: the number of injective homomorphisms of the first into the second (Mathlib `SimpleGraph.labelledCopyCount`)" },
  { name := phrase!"graph obtained from $v$ by replacing $v$ with a copy of $v$", ty := GR ⟶ P ⟶ P ⟶ GR,
    value := .constAt (C0 + 12) [P],
    doc := "of a simple graph and two vertices `t` and `s`: `t` loses its neighbours and gets those of `s`, without an edge between the two (Mathlib `SimpleGraph.replaceVertex G s t`)" },
  { name := phrase!"extremal number of $v$ on $v$ vertices", ty := GR ⟶ .real ⟶ .real,
    value := close <| lamT GR (fun _ => tt) fun h => lamT .real (fun _ => tt) fun n => k2 (C0 + 13) n h,
    doc := "of a simple graph `H` and a natural number `n`: the largest number of edges of an `H`-free simple graph on `n` vertices (Mathlib `SimpleGraph.extremalNumber`)" },
  { name := phrase!"turán density of $v$", ty := GR ⟶ .real,
    value := .constAt (C0 + 14) [P],
    doc := "of a simple graph `H`: the limit of its extremal number on `n` vertices divided by `n(n-1)/2` (Mathlib `SimpleGraph.turanDensity`)" },
  { name := phrase!"matrix obtained from $v$ by replacing row $v$ with $v$", ty := MAT ⟶ Q ⟶ (Q ⟶ P) ⟶ MAT,
    value := .constAt (C0 + 20) [P, Q],
    doc := "of a square matrix, an index and a vector (Mathlib `Matrix.updateRow`)" },
  { name := phrase!"matrix obtained from $v$ by replacing column $v$ with $v$", ty := MAT ⟶ Q ⟶ (Q ⟶ P) ⟶ MAT,
    value := .constAt (C0 + 21) [P, Q],
    doc := "of a square matrix, an index and a vector (Mathlib `Matrix.updateCol`)" },
  { name := phrase!"outer product of $v$ and $v$", ty := (Q ⟶ P) ⟶ (Q ⟶ P) ⟶ MAT,
    value := .constAt (C0 + 22) [P, Q],
    doc := "of two vectors indexed by a finite index set: the square matrix with `v i * w j` in row `i` and column `j` (Mathlib `Matrix.vecMulVec`)" },
  { name := phrase!"elementary matrix scaling row $v$ by $v$", ty := Q ⟶ P ⟶ MAT,
    value := .constAt (C0 + 24) [P, Q],
    doc := "the diagonal matrix with `c` in row `i` and `1` in the other rows (Mathlib `Matrix.rowScale i c`)" },
  { name := phrase!"polynomial of the primitive $v$th roots of unity in $v$", ty := .real ⟶ SP ⟶ POL,
    value := close <| lamT .real (fun _ => tt) fun n => lamT SP (fun _ => tt) fun _ => k1 (C0 + 28) n,
    doc := "over an integral domain: the product of `X - μ` over its primitive `n`th roots of unity `μ` (Mathlib `Polynomial.cyclotomic' n K`)" },
  { name := phrase!"trinomial with coefficients $v$, $v$ and $v$ at degrees $v$, $v$ and $v$", ty := P ⟶ P ⟶ P ⟶ .real ⟶ .real ⟶ .real ⟶ POL,
    value := .constAt (C0 + 32) [P],
    doc := "over a ring: `u X^k + v X^m + w X^n` (Mathlib `Polynomial.trinomial k m n u v w`)" },
  { name := phrase!"pre-hilbert polynomial of degree $v$ and shift $v$ over $v$", ty := .real ⟶ .real ⟶ SP ⟶ POL,
    value := close <| lamT .real (fun _ => tt) fun d => lamT .real (fun _ => tt) fun k => lamT SP (fun _ => tt) fun _ => k2 (C0 + 33) d k,
    doc := "over a field, for natural numbers `d` and `k`: the polynomial `binom(X - k + d, d)`, the Hilbert polynomial of `X^k/(1-X)^(d+1)` (Mathlib `Polynomial.preHilbertPoly F d k`)" },
  { name := phrase!"hilbert polynomial of $v$ with exponent $v$", ty := POL ⟶ .real ⟶ POL,
    value := .constAt (C0 + 29) [P],
    doc := "of a polynomial `p` over a field and a natural number `d`: the polynomial that gives the coefficients of the power series `p/(1-X)^d` from some degree on (Mathlib `Polynomial.hilbertPoly p d`)" },
  { name := phrase!"scalar evaluation of $v$ at $v$", ty := cls 180 Q ⟶ P ⟶ P,
    value := .constAt (C0 + 38) [P, Q],
    doc := "of a polynomial over a commutative ring at an element of an algebra over it: the sum of its coefficients times the powers of the element (Mathlib `Polynomial.smeval`)" },
  { name := phrase!"circulant matrix of $v$", ty := (Q ⟶ P) ⟶ MAT,
    value := .constAt (C0 + 39) [P, Q],
    doc := "of a vector indexed by a finite additive group: the square matrix with `v (i - j)` in row `i` and column `j` (Mathlib `Matrix.circulant`)" },
  { name := phrase!"newton step of $v$ at $v$", ty := POL ⟶ P ⟶ P,
    value := .constAt (C0 + 30) [P],
    doc := "of a polynomial over a commutative ring at an element: `x - f(x)/f'(x)`, where `f'(x)` is a unit, and `x - 0` otherwise (Mathlib `Polynomial.newtonMap`)" }]
-- «SegE3: notations»
def methods : List Method := []
end SegE3
#guard SegE3.K0 == SegD3.K0 + SegD3.classes.length
#guard SegE3.C0 == SegD3.C0 + SegD3.table.length

namespace SegF3
/-- The number of the first class of the segment, and of its first constant. -/
def K0 : Nat := 652
def C0 : Nat := 721
-- «SegF3: classes»
def classes : List TyCon := [
  -- (round 3: C*-algebras as Mathlib's classes, properties of normed and locally convex spaces,
  -- measurable structures with operations, diffeologies, extended (semi)normed monoids)
  { name := w!"unital C*-algebra", lean := w!"CStarAlgebra", gives := [91, 93, 29, 94] },                      -- K0 + 0
  { name := w!"non-unital C*-algebra", lean := w!"NonUnitalCStarAlgebra", gives := [209, 29] },              -- K0 + 1
  { name := w!"commutative C*-algebra", lean := w!"CommCStarAlgebra", gives := [K0 + 0, 151] },              -- K0 + 2
  { name := w!"non-unital commutative C*-algebra", lean := w!"NonUnitalCommCStarAlgebra", gives := [K0 + 1, SegC1.K0 + 47] }, -- K0 + 3
  { name := w!"W*-algebra", lean := w!"WStarAlgebra", needs := [K0 + 0], prop := true },                    -- K0 + 4
  { name := w!"solid norm", lean := w!"HasSolidNorm", needs := [26, 81], prop := true },                    -- K0 + 5
  { name := w!"closed sets approximable from above", lean := w!"HasOuterApproxClosed", needs := [13], prop := true }, -- K0 + 6
  { name := w!"smooth bump functions", lean := w!"HasContDiffBump", needs := [26, 27], prop := true },      -- K0 + 7
  { name := w!"separating dual", lean := w!"SeparatingDual", args := [.real], needs := [24, 13, 35], prop := true }, -- K0 + 8
  { name := w!"polynormable", lean := w!"PolynormableSpace", args := [.real], needs := [24, 35, 13], prop := true }, -- K0 + 9
  { name := w!"Montel", lean := w!"MontelSpace", args := [.real], needs := [26, 27], prop := true },        -- K0 + 10
  { name := w!"quasi-complete", lean := w!"QuasiCompleteSpace", args := [.real], needs := [26, 27], prop := true }, -- K0 + 11
  { name := w!"measurable constant joins", lean := w!"MeasurableSup", needs := [85, 81], prop := true }, -- K0 + 12
  { name := w!"measurable constant meets", lean := w!"MeasurableInf", needs := [85, 81], prop := true }, -- K0 + 13
  { name := w!"measurable division", lean := w!"MeasurableDiv₂", needs := [85, 4], prop := true },          -- K0 + 14
  { name := w!"measurable constant quotients", lean := w!"MeasurableDiv", needs := [85, 4], prop := true }, -- K0 + 15
  { name := w!"diffeological space", lean := w!"DiffeologicalSpace" },                                      -- K0 + 16
  { name := w!"extended seminormed additive monoid", lean := w!"ESeminormedAddMonoid", needs := [13], gives := [167], carried := [.add] }, -- K0 + 17
  { name := w!"extended normed additive monoid", lean := w!"ENormedAddMonoid", needs := [13], gives := [K0 + 17], carried := [.add] }, -- K0 + 18
  { name := w!"extended seminormed additive commutative monoid", lean := w!"ESeminormedAddCommMonoid", needs := [13], gives := [K0 + 17, 169], carried := [.add] }, -- K0 + 19
  { name := w!"extended normed additive commutative monoid", lean := w!"ENormedAddCommMonoid", needs := [13], gives := [K0 + 19, K0 + 18], carried := [.add] }, -- K0 + 20
  { name := w!"extended seminormed monoid", lean := w!"ESeminormedMonoid", needs := [13], gives := [3], carried := [.mul] }, -- K0 + 21
  { name := w!"extended normed monoid", lean := w!"ENormedMonoid", needs := [13], gives := [K0 + 21], carried := [.mul] }, -- K0 + 22
  { name := w!"extended seminormed commutative monoid", lean := w!"ESeminormedCommMonoid", needs := [13], gives := [K0 + 21, 80], carried := [.mul] }, -- K0 + 23
  { name := w!"extended normed commutative monoid", lean := w!"ENormedCommMonoid", needs := [13], gives := [K0 + 23, K0 + 22], carried := [.mul] }, -- K0 + 24
  -- (round 3, second batch: measurable actions, RCLike normed fields, homogeneous norms)
  { name := w!"measurable action", lean := w!"MeasurableSMul", args := [.par 1], needs := [85, 178], argNeeds := [4, 85], prop := true }, -- K0 + 25
  { name := w!"jointly measurable action", lean := w!"MeasurableSMul₂", args := [.par 1], needs := [85, 178], argNeeds := [4, 85], prop := true }, -- K0 + 26
  { name := w!"RCLike", lean := w!"IsRCLikeNormedField", needs := [39], prop := true },                    -- K0 + 27
  { name := w!"absolutely homogeneous norm", lean := w!"NormSMulClass", args := [.real], needs := [26, 27], prop := true }] -- K0 + 28
-- «SegF3: constants» `(type, TeX name, Lean name, the classes it needs)`
def table : List (Ty × Codes × Codes × List Ty) := [
  -- (round 3: sets of metric spaces and of real normed spaces, points between points, maps)
  (SP ⟶ .prop, w!"\\operatorname{Cospherical}", w!"Leanify.Types.IsCosphericalSet", [cls 15]),                  -- C0 + 0
  (SP ⟶ .prop, w!"\\operatorname{Concyclic}", w!"Leanify.Types.IsConcyclicSet", [cls 26, clsR 27]),             -- C0 + 1
  (P ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{Wbtw}", w!"Leanify.Types.WbtwOf", [cls 26, clsR 27]),                 -- C0 + 2
  (P ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{Sbtw}", w!"Leanify.Types.SbtwOf", [cls 26, clsR 27]),                 -- C0 + 3
  (PQ ⟶ .prop, w!"\\operatorname{CompactOperator}", w!"Leanify.Types.IsCompactOperatorMap", [cls 7, cls 13, cls 13 Q]), -- C0 + 4
  (SP ⟶ .prop, w!"\\operatorname{AbsConvex}", w!"Leanify.Types.IsAbsConvexSet", [cls 26, clsR 27]),            -- C0 + 5
  (SP ⟶ .prop, w!"\\operatorname{VonNBounded}", w!"Leanify.Types.IsVonNBoundedSet", [cls 26, clsR 27]),        -- C0 + 6
  (SP ⟶ .prop, w!"\\operatorname{AnalyticSet}", w!"Leanify.Types.IsAnalyticSet", [cls 13]),                    -- C0 + 7
  (SP ⟶ .prop, w!"\\operatorname{Ample}", w!"Leanify.Types.IsAmpleSet", [cls 26, clsR 27]),                     -- C0 + 8
  (SP ⟶ SP ⟶ SP, w!"\\operatorname{convexJoin}", w!"Leanify.Types.convexJoinOf", [cls 26, clsR 27]),           -- C0 + 9
  (SP ⟶ SP, w!"\\operatorname{balancedCore}", w!"Leanify.Types.balancedCoreOf", [cls 26, clsR 27]),            -- C0 + 10
  (SP ⟶ SP, w!"\\operatorname{balancedHull}", w!"Leanify.Types.balancedHullOf", [cls 26, clsR 27]),            -- C0 + 11
  (SP ⟶ SP, w!"\\operatorname{intrinsicInterior}", w!"Leanify.Types.intrinsicInteriorOf", [cls 26, clsR 27]),  -- C0 + 12
  (SP ⟶ SP, w!"\\operatorname{intrinsicClosure}", w!"Leanify.Types.intrinsicClosureOf", [cls 26, clsR 27]),    -- C0 + 13
  (SP ⟶ SP, w!"\\operatorname{intrinsicFrontier}", w!"Leanify.Types.intrinsicFrontierOf", [cls 26, clsR 27]),  -- C0 + 14
  (SP ⟶ SP, w!"\\operatorname{exposed}", w!"Leanify.Types.exposedPointsOf", [cls 26, clsR 27]),                -- C0 + 15
  (SP ⟶ SP ⟶ .prop, w!"\\operatorname{IsExtreme}", w!"Leanify.Types.IsExtremeIn", [cls 26, clsR 27]),         -- C0 + 16
  (P ⟶ P, w!"\\operatorname{normalize}", w!"Leanify.Types.normalizeVecOf", [cls 26, clsR 27]),                 -- C0 + 17
  (SP ⟶ P ⟶ SP, w!"\\operatorname{tangentCone}", w!"Leanify.Types.tangentConeAtOf", [cls 26, clsR 27]),       -- C0 + 18
  (SP ⟶ P ⟶ SP, w!"\\operatorname{posTangentCone}", w!"Leanify.Types.posTangentConeAtOf", [cls 26, clsR 27]), -- C0 + 19
  (P ⟶ P ⟶ SP, w!"\\operatorname{affineSegment}", w!"Leanify.Types.affineSegmentOf", [cls 26, clsR 27]),      -- C0 + 20
  (SP ⟶ SP ⟶ .prop, w!"\\operatorname{MeasurablySeparable}", w!"Leanify.Types.MeasurablySeparableOf", [cls 85]), -- C0 + 21
  (PQ ⟶ .prop, w!"\\operatorname{Conformal}", w!"Leanify.Types.IsConformalOf", [cls 26, clsR 27, cls 26 Q, clsR 27 Q]), -- C0 + 22
  (PQ ⟶ P ⟶ .prop, w!"\\operatorname{ConformalAt}", w!"Leanify.Types.ConformalAtOf", [cls 26, clsR 27, cls 26 Q, clsR 27 Q]), -- C0 + 23
  (PQ ⟶ .prop, w!"\\operatorname{TemperateGrowth}", w!"Leanify.Types.HasTemperateGrowthMap", [cls 26, clsR 27, cls 26 Q, clsR 27 Q]), -- C0 + 24
  (PQ ⟶ .prop, w!"\\operatorname{DSmooth}", w!"Leanify.Types.IsDSmoothMap", [cls (K0 + 16), cls (K0 + 16) Q]), -- C0 + 25
  (P ⟶ .real ⟶ P ⟶ P, w!"\\operatorname{inversion}", w!"Leanify.Types.inversionOf", [cls 26, clsR 28]),     -- C0 + 26
  (SP ⟶ SP ⟶ P ⟶ P, w!"\\operatorname{gaugeRescale}", w!"Leanify.Types.gaugeRescaleOf", [cls 26, clsR 27]), -- C0 + 27
  (P ⟶ P, w!"\\operatorname{Exp}", w!"Leanify.Types.ringExpOf", [cls 91]),                                   -- C0 + 28
  (P, w!"\\operatorname{I}", w!"Leanify.Types.rclikeIOf", [cls 38])]                                          -- C0 + 29
/-- `W^*` as it is written before `-algebra`, with and without braces around the star. -/
def wstar : List MTok := [.id [87], .sym 94, .sym 42]
def wstarBraced : List MTok := [.id [87], .sym 94, .lb, .sym 42, .rb]
-- «SegF3: nouns of types»
def kinds : List Noun := [
  kind [PItem.w w!"unital", PItem.m cstar, PItem.w w!"-", PItem.w w!"algebra"] [PItem.w w!"unital", PItem.m cstar, PItem.w w!"-", PItem.w w!"algebras"] [K0 + 0]
    "`unital $C^*$-algebra`: a complete complex normed algebra with a star for which `‖a* a‖ = ‖a‖²`, as Mathlib's class (Mathlib `CStarAlgebra`)",
  kind [PItem.w w!"unital", PItem.m cstarBraced, PItem.w w!"-", PItem.w w!"algebra"] [PItem.w w!"unital", PItem.m cstarBraced, PItem.w w!"-", PItem.w w!"algebras"] [K0 + 0]
    "as `unital $C^*$-algebra` (Mathlib `CStarAlgebra`)",
  kind [PItem.w w!"nonunital", PItem.m cstar, PItem.w w!"-", PItem.w w!"algebra"] [PItem.w w!"nonunital", PItem.m cstar, PItem.w w!"-", PItem.w w!"algebras"] [K0 + 1]
    "`non-unital $C^*$-algebra`: a complete complex normed algebra, not necessarily with a `1`, with a star for which `‖a* a‖ = ‖a‖²` (Mathlib `NonUnitalCStarAlgebra`)",
  kind [PItem.w w!"nonunital", PItem.m cstarBraced, PItem.w w!"-", PItem.w w!"algebra"] [PItem.w w!"nonunital", PItem.m cstarBraced, PItem.w w!"-", PItem.w w!"algebras"] [K0 + 1]
    "as `non-unital $C^*$-algebra` (Mathlib `NonUnitalCStarAlgebra`)",
  kind [PItem.w w!"commutative", PItem.m cstar, PItem.w w!"-", PItem.w w!"algebra"] [PItem.w w!"commutative", PItem.m cstar, PItem.w w!"-", PItem.w w!"algebras"] [K0 + 2]
    "`commutative $C^*$-algebra`: a unital $C^*$-algebra whose multiplication is commutative (Mathlib `CommCStarAlgebra`)",
  kind [PItem.w w!"commutative", PItem.m cstarBraced, PItem.w w!"-", PItem.w w!"algebra"] [PItem.w w!"commutative", PItem.m cstarBraced, PItem.w w!"-", PItem.w w!"algebras"] [K0 + 2]
    "as `commutative $C^*$-algebra` (Mathlib `CommCStarAlgebra`)",
  kind [PItem.w w!"nonunital", PItem.w w!"commutative", PItem.m cstar, PItem.w w!"-", PItem.w w!"algebra"] [PItem.w w!"nonunital", PItem.w w!"commutative", PItem.m cstar, PItem.w w!"-", PItem.w w!"algebras"] [K0 + 3]
    "`non-unital commutative $C^*$-algebra` (Mathlib `NonUnitalCommCStarAlgebra`)",
  kind [PItem.m wstar, PItem.w w!"-", PItem.w w!"algebra"] [PItem.m wstar, PItem.w w!"-", PItem.w w!"algebras"] [K0 + 0, K0 + 4]
    "`$W^*$-algebra`: a unital $C^*$-algebra that is the dual of a Banach space, a von Neumann algebra in the sense of Sakai (Mathlib `CStarAlgebra`, `WStarAlgebra`)",
  kind [PItem.m wstarBraced, PItem.w w!"-", PItem.w w!"algebra"] [PItem.m wstarBraced, PItem.w w!"-", PItem.w w!"algebras"] [K0 + 0, K0 + 4]
    "as `$W^*$-algebra` (Mathlib `WStarAlgebra`)",
  kind phrase!"von neumann algebra" phrase!"von neumann algebras" [K0 + 0, K0 + 4] "a $C^*$-algebra with a Banach space predual (Mathlib `CStarAlgebra`, `WStarAlgebra`)",
  kind phrase!"normed lattice-ordered group" phrase!"normed lattice-ordered groups" [26, 81, 171, K0 + 5]
    "a normed group with a lattice order for which addition is monotone and `|a| ≤ |b|` gives `‖a‖ ≤ ‖b‖` (Mathlib `NormedAddCommGroup`, `Lattice`, `IsOrderedAddMonoid`, `HasSolidNorm`)",
  kind phrase!"diffeological space" phrase!"diffeological spaces" [K0 + 16] "a set with a diffeology: the smooth maps (plots) from the spaces `ℝⁿ` into it (Mathlib `DiffeologicalSpace`)",
  kind phrase!"extended seminormed additive monoid" phrase!"extended seminormed additive monoids" [13, K0 + 17]
    "an additive monoid with a continuous extended seminorm `‖x‖ₑ ∈ [0, ∞]` that is subadditive (Mathlib `ESeminormedAddMonoid`)",
  kind phrase!"extended normed additive monoid" phrase!"extended normed additive monoids" [13, K0 + 18]
    "an extended seminormed additive monoid in which only `0` has extended norm `0` (Mathlib `ENormedAddMonoid`)",
  kind phrase!"extended seminormed additive commutative monoid" phrase!"extended seminormed additive commutative monoids" [13, K0 + 19]
    "(Mathlib `ESeminormedAddCommMonoid`)",
  kind phrase!"extended normed additive commutative monoid" phrase!"extended normed additive commutative monoids" [13, K0 + 20]
    "(Mathlib `ENormedAddCommMonoid`)",
  kind phrase!"extended seminormed monoid" phrase!"extended seminormed monoids" [13, K0 + 21]
    "a monoid with a continuous extended seminorm `‖x‖ₑ ∈ [0, ∞]` with `‖1‖ₑ = 0` and `‖x y‖ₑ ≤ ‖x‖ₑ + ‖y‖ₑ` (Mathlib `ESeminormedMonoid`)",
  kind phrase!"extended normed monoid" phrase!"extended normed monoids" [13, K0 + 22]
    "an extended seminormed monoid in which only `1` has extended norm `0` (Mathlib `ENormedMonoid`)",
  kind phrase!"extended seminormed commutative monoid" phrase!"extended seminormed commutative monoids" [13, K0 + 23]
    "(Mathlib `ESeminormedCommMonoid`)",
  kind phrase!"extended normed commutative monoid" phrase!"extended normed commutative monoids" [13, K0 + 24]
    "(Mathlib `ENormedCommMonoid`)",
  kindOver phrase!"measurable action set" phrase!"measurable action sets" [cls 85, clsOver 178 Q, clsOver (K0 + 25) Q]
    "over a measurable group `G` of the article: a measurable space with an action of `G` that is measurable in each variable (Mathlib `MeasurableSMul G X`)",
  kindOver phrase!"jointly measurable action set" phrase!"jointly measurable action sets" [cls 85, clsOver 178 Q, clsOver (K0 + 26) Q]
    "over a measurable group `G` of the article: `(g, x) ↦ g • x` is measurable (Mathlib `MeasurableSMul₂ G X`)",
  kind phrase!"rclike field" phrase!"rclike fields" [38] "`RCLike field`: the real or the complex numbers, as a normed field with a star and the real numbers in it (Mathlib `RCLike`)"]
/-- A phrase after a noun of types (`a space $X$ with smooth bump functions`, `$X$ has smooth bump functions`):
the type has the class `c` too. -/
def kindWith (p : Phrase) (c : Nat) (doc : String) : Modifier :=
  { phrase := p, prenominal := false, ty := .kind 0, doc, pred := .lam (.kind 0) .tt (.inst (cls c)) }
/-- The same of a class over the real numbers (`SeparatingDual ℝ E`). -/
def kindWithR (p : Phrase) (c : Nat) (doc : String) : Modifier :=
  { phrase := p, prenominal := false, ty := .kind 0, doc, pred := .lam (.kind 0) .tt (.inst (clsR c)) }
/-- An adjective of a space over the real numbers (`a Montel real normed space`). -/
def kindAdjR (p : Phrase) (c : Nat) (doc : String) : Modifier :=
  { phrase := p, prenominal := true, ty := .kind 0, doc, pred := .lam (.kind 0) .tt (.inst (clsR c)) }
-- «SegF3: modifiers of nouns of types»
def kindMods : List Modifier := [
  kindWith phrase!"with closed sets approximable from above" (K0 + 6) "of a topological space: the indicator function of every closed set is the decreasing limit of bounded continuous functions (Mathlib `HasOuterApproxClosed`)",
  kindWith phrase!"with smooth bump functions" (K0 + 7) "of a real normed space: it has smooth bump functions of every radius around every point (Mathlib `HasContDiffBump`)",
  kindWithR phrase!"with separating dual" (K0 + 8) "of a real topological vector space: the continuous linear forms separate its points (Mathlib `SeparatingDual ℝ E`)",
  kindAdjR phrase!"polynormable" (K0 + 9) "of a real topological vector space: its topology is given by a family of seminorms (Mathlib `PolynormableSpace ℝ E`)",
  kindAdjR phrase!"montel" (K0 + 10) "of a real normed space: every closed von Neumann bounded set is compact, the Heine-Borel property (Mathlib `MontelSpace ℝ E`)",
  kindAdjR phrase!"quasi-complete" (K0 + 11) "of a real normed space: every closed von Neumann bounded set is complete (Mathlib `QuasiCompleteSpace ℝ E`)",
  kindWith phrase!"with measurable constant joins" (K0 + 12) "of a lattice with a measurable structure: `x ↦ c ⊔ x` and `x ↦ x ⊔ c` are measurable for every `c` (Mathlib `MeasurableSup`)",
  kindWith phrase!"with measurable constant meets" (K0 + 13) "of a lattice with a measurable structure: `x ↦ c ⊓ x` and `x ↦ x ⊓ c` are measurable for every `c` (Mathlib `MeasurableInf`)",
  kindWith phrase!"with measurable division" (K0 + 14) "of a group with a measurable structure: `(x, y) ↦ x / y` is measurable (Mathlib `MeasurableDiv₂`)",
  kindAdj phrase!"rclike" (K0 + 27) "of a normed field: its structure is that of the real or of the complex numbers (Mathlib `IsRCLikeNormedField`)",
  kindWithR phrase!"with absolutely homogeneous norm" (K0 + 28) "of a real normed space: `‖r • x‖ = |r| ‖x‖` (Mathlib `NormSMulClass ℝ E`)",
  kindWith phrase!"with measurable constant quotients" (K0 + 15) "of a group with a measurable structure: `x ↦ c / x` and `x ↦ x / c` are measurable for every `c` (Mathlib `MeasurableDiv`)"]
-- «SegF3: nouns»
def nouns : List Noun := [
  -- (nouns, not adjectives: `analytic` is an adjective of functions of the numbers)
  subsetNoun phrase!"analytic set" phrase!"analytic sets" (k1 (C0 + 7)) "of a topological space: the empty set or a continuous image of a Polish space (Mathlib `MeasureTheory.AnalyticSet`)",
  subsetNoun phrase!"analytic subset" phrase!"analytic subsets" (k1 (C0 + 7)) "(Mathlib `MeasureTheory.AnalyticSet`)",
  mapNoun phrase!"compact operator" phrase!"compact operators" (kk1 (C0 + 4)) "from a space with a `0` to a topological space: some neighbourhood of `0` goes into a compact set (Mathlib `IsCompactOperator`)",
  relNoun phrase!"extreme subset" phrase!"extreme subsets" (fun a b => k2 (C0 + 16) a b)
    "of a subset `A` of a real normed space: a subset `B` of it such that an open segment with ends in `A` that meets `B` has its ends in `B` (Mathlib `IsExtreme ℝ A B`)",
  relElemNoun phrase!"exposed point" phrase!"exposed points" (fun a x => app (k1 (C0 + 15) a) x)
    "of a subset of a real normed space: a point of it that some continuous linear form, on the subset, takes as its only maximum (Mathlib `Set.exposedPoints ℝ`)"]
-- «SegF3: modifiers»
def mods : List Modifier := [
  preS phrase!"cospherical" (k1 (C0 + 0)) "of a subset of a metric space: its points are at the same distance from some point (Mathlib `EuclideanGeometry.Cospherical`)",
  preS phrase!"concyclic" (k1 (C0 + 1)) "of a subset of a real normed space: cospherical and coplanar (Mathlib `EuclideanGeometry.Concyclic`)",
  { phrase := phrase!"weakly between $v$ and $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun x => lamT P (fun _ => tt) fun z => lamT P (fun _ => tt) fun y => app (k2 (C0 + 2) x y) z,
    doc := "of three points of a real normed space: the point lies on the closed segment between the two (Mathlib `Wbtw ℝ x y z`)" },
  { phrase := phrase!"strictly between $v$ and $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun x => lamT P (fun _ => tt) fun z => lamT P (fun _ => tt) fun y => app (k2 (C0 + 3) x y) z,
    doc := "of three points of a real normed space: the point lies on the segment between the two and is neither of them (Mathlib `Sbtw ℝ x y z`)" },
  preS phrase!"absolutely convex" (k1 (C0 + 5)) "of a subset of a real normed space: balanced and convex (Mathlib `AbsConvex ℝ`)",
  preS phrase!"von neumann bounded" (k1 (C0 + 6)) "of a subset of a real normed space: every neighbourhood of `0` absorbs it (Mathlib `Bornology.IsVonNBounded ℝ`)",
  preS phrase!"ample" (k1 (C0 + 8)) "of a subset of a real normed space: the convex hull of each of its connected components is the whole space (Mathlib `AmpleSet`)",
  { phrase := phrase!"measurably separable from $v$", prenominal := false, ty := SP,
    pred := close <| lamT SP (fun _ => tt) fun t => lamT SP (fun _ => tt) fun s => k2 (C0 + 21) s t,
    doc := "of two subsets of a measurable space: some measurable set contains the first and is disjoint from the second (Mathlib `MeasureTheory.MeasurablySeparable`)" },
  mapAdj phrase!"conformal" (kk1 (C0 + 22)) "of a map between real normed spaces: conformal at every point (Mathlib `Conformal`)",
  { phrase := phrase!"conformal at $v$", prenominal := false, ty := PQ,
    pred := close <| lamT P (fun _ => tt) fun x => lamT PQ (fun _ => tt) fun f => kk2 (C0 + 23) f x,
    doc := "of a map between real normed spaces and a point: its derivative there is a nonzero multiple of a linear isometry (Mathlib `ConformalAt`)" },
  { phrase := phrase!"of temperate growth", prenominal := false, ty := PQ, pred := mapP (kk1 (C0 + 24)),
    doc := "of a map between real normed spaces: smooth, and each of its derivatives grows at most polynomially (Mathlib `Function.HasTemperateGrowth`)" },
  { phrase := phrase!"with temperate growth", prenominal := false, ty := PQ, pred := mapP (kk1 (C0 + 24)),
    doc := "(Mathlib `Function.HasTemperateGrowth`)" },
  mapAdj phrase!"d-smooth" (kk1 (C0 + 25)) "of a map between diffeological spaces: it takes plots to plots (Mathlib `Diffeology.DSmooth`)"]
-- «SegF3: notions»
def notions : List Notion := [
  { name := phrase!"convex join of $v$ and $v$", ty := SP ⟶ SP ⟶ SP, value := .constAt (C0 + 9) [P],
    doc := "of two subsets of a real normed space: the union of the segments from a point of the one to a point of the other (Mathlib `convexJoin ℝ`)" },
  { name := phrase!"balanced core of $v$", ty := SP ⟶ SP, value := .constAt (C0 + 10) [P],
    doc := "of a subset of a real normed space: the largest balanced subset of it (Mathlib `balancedCore ℝ`)" },
  { name := phrase!"balanced hull of $v$", ty := SP ⟶ SP, value := .constAt (C0 + 11) [P],
    doc := "of a subset of a real normed space: the smallest balanced set that contains it (Mathlib `balancedHull ℝ`)" },
  { name := phrase!"intrinsic interior of $v$", ty := SP ⟶ SP, value := .constAt (C0 + 12) [P],
    doc := "of a subset of a real normed space: its interior in its affine span (Mathlib `intrinsicInterior ℝ`)" },
  { name := phrase!"intrinsic closure of $v$", ty := SP ⟶ SP, value := .constAt (C0 + 13) [P],
    doc := "of a subset of a real normed space: its closure in its affine span (Mathlib `intrinsicClosure ℝ`)" },
  { name := phrase!"intrinsic frontier of $v$", ty := SP ⟶ SP, value := .constAt (C0 + 14) [P],
    doc := "of a subset of a real normed space: its frontier in its affine span (Mathlib `intrinsicFrontier ℝ`)" },
  { name := phrase!"set of exposed points of $v$", ty := SP ⟶ SP, value := .constAt (C0 + 15) [P],
    doc := "of a subset of a real normed space (Mathlib `Set.exposedPoints ℝ`)" },
  { name := phrase!"unit vector in the direction of $v$", ty := P ⟶ P, value := .constAt (C0 + 17) [P],
    doc := "of a vector of a real normed space: the vector divided by its norm, and `0` of `0` (Mathlib `NormedSpace.normalize`)" },
  { name := phrase!"tangent cone of $v$ at $v$", ty := SP ⟶ P ⟶ SP, value := .constAt (C0 + 18) [P],
    doc := "of a subset of a real normed space at a point: the limits of the directions `c_n (y_n - x)` with `y_n` in the set (Mathlib `tangentConeAt ℝ`)" },
  { name := phrase!"positive tangent cone of $v$ at $v$", ty := SP ⟶ P ⟶ SP, value := .constAt (C0 + 19) [P],
    doc := "of a subset of a real normed space at a point (Mathlib `posTangentConeAt`)" },
  { name := phrase!"affine segment between $v$ and $v$", ty := P ⟶ P ⟶ SP, value := .constAt (C0 + 20) [P],
    doc := "of two points of a real normed space: the points weakly between them (Mathlib `affineSegment ℝ`)" },
  { name := phrase!"inversion of $v$ in the sphere with center $v$ and radius $v$", ty := P ⟶ P ⟶ .real ⟶ P,
    value := close <| lamT P (fun _ => tt) fun x => lamT P (fun _ => tt) fun c => lamT .real (fun _ => tt) fun r => app (k2 (C0 + 26) c r) x,
    doc := "of a point of a real inner product space: the point `y` on the ray from the center through it with `d(x, c) d(y, c) = r²` (Mathlib `EuclideanGeometry.inversion`)" },
  { name := phrase!"exponential of $v$", ty := P ⟶ P, value := .constAt (C0 + 28) [P],
    doc := "of an element of a normed ring: the sum of the series `∑ xⁿ/n!` where it is a `ℚ`-algebra (Mathlib `NormedSpace.exp`)" },
  { name := phrase!"imaginary unit of $v$", ty := SP ⟶ P, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 29),
    doc := "of an RCLike field: `i` in the complex numbers, `0` in the real numbers (Mathlib `RCLike.I`)" },
  { name := phrase!"gauge rescaling of $v$ from $v$ to $v$", ty := P ⟶ SP ⟶ SP ⟶ P,
    value := close <| lamT P (fun _ => tt) fun x => lamT SP (fun _ => tt) fun a => lamT SP (fun _ => tt) fun b => app (k2 (C0 + 27) a b) x,
    doc := "of a point of a real normed space and two subsets: the point scaled by the ratio of its gauges for the first and for the second set (Mathlib `gaugeRescale`)" }]
-- «SegF3: notations»
def methods : List Method := []
end SegF3
#guard SegF3.K0 == SegE3.K0 + SegE3.classes.length
#guard SegF3.C0 == SegE3.C0 + SegE3.table.length

/-! ### The open segments

The segments above are closed: their first numbers are numerals, so the number of each of
their entries is fixed, and an entry above may name it (`gives := [SegC1.K0 + 16]`, or the
numeral). New entries go into the segments below
(`mathlib-gap/README.md`, Working in parallel). -/

namespace SegA4
/-- The number of the first class of the segment, and of its first constant. -/
def K0 : Nat := 681
def C0 : Nat := 751
-- «SegA4: classes»
def classes : List TyCon := [
  { name := w!"measure space", lean := w!"MeasureTheory.MeasureSpace", gives := [85] },                    -- K0 + 0
  { name := w!"continuous translations", lean := w!"ContinuousConstSMul", args := [.par 1], needs := [13, 178], argNeeds := [4], prop := true }, -- K0 + 1
  { name := w!"continuous star", lean := w!"ContinuousStar", needs := [13, 324], prop := true },          -- K0 + 2
  -- (categories: a small category, and the sort of its morphisms, indexed by two objects)
  { name := w!"category", lean := w!"Leanify.Types.SmallCategory" },                                       -- K0 + 3
  { name := w!"morphism", lean := w!"Leanify.Types.ArrowsOf", needs := [K0 + 3] },                          -- K0 + 4
  -- (categories with more structure or with limits of some shape)
  { name := w!"zero morphisms", lean := w!"CategoryTheory.Limits.HasZeroMorphisms", needs := [K0 + 3] },  -- K0 + 5
  { name := w!"preadditive category", lean := w!"CategoryTheory.Preadditive", needs := [K0 + 3], gives := [K0 + 5] },  -- K0 + 6
  { name := w!"monoidal category", lean := w!"CategoryTheory.MonoidalCategory", needs := [K0 + 3] },  -- K0 + 7
  { name := w!"abelian category", lean := w!"CategoryTheory.Abelian", needs := [K0 + 3], gives := [K0 + 6, K0 + 5, K0 + 9, K0 + 10, K0 + 16, K0 + 20, K0 + 21, K0 + 22, K0 + 26, K0 + 27] },  -- K0 + 8
  { name := w!"zero object", lean := w!"CategoryTheory.Limits.HasZeroObject", needs := [K0 + 3], prop := true },  -- K0 + 9
  { name := w!"pullbacks", lean := w!"CategoryTheory.Limits.HasPullbacks", needs := [K0 + 3], prop := true },  -- K0 + 10
  { name := w!"pushouts", lean := w!"CategoryTheory.Limits.HasPushouts", needs := [K0 + 3], prop := true },  -- K0 + 11
  { name := w!"initial object", lean := w!"CategoryTheory.Limits.HasInitial", needs := [K0 + 3], prop := true },  -- K0 + 12
  { name := w!"terminal object", lean := w!"CategoryTheory.Limits.HasTerminal", needs := [K0 + 3], prop := true },  -- K0 + 13
  { name := w!"finite products", lean := w!"CategoryTheory.Limits.HasFiniteProducts", needs := [K0 + 3], prop := true },  -- K0 + 14
  { name := w!"finite coproducts", lean := w!"CategoryTheory.Limits.HasFiniteCoproducts", needs := [K0 + 3], prop := true },  -- K0 + 15
  { name := w!"finite limits", lean := w!"CategoryTheory.Limits.HasFiniteLimits", needs := [K0 + 3], prop := true },  -- K0 + 16
  { name := w!"finite colimits", lean := w!"CategoryTheory.Limits.HasFiniteColimits", needs := [K0 + 3], prop := true },  -- K0 + 17
  { name := w!"equalizers", lean := w!"CategoryTheory.Limits.HasEqualizers", needs := [K0 + 3], prop := true },  -- K0 + 18
  { name := w!"coequalizers", lean := w!"CategoryTheory.Limits.HasCoequalizers", needs := [K0 + 3], prop := true },  -- K0 + 19
  { name := w!"kernels", lean := w!"CategoryTheory.Limits.HasKernels", needs := [K0 + 3, K0 + 5], prop := true },  -- K0 + 20
  { name := w!"cokernels", lean := w!"CategoryTheory.Limits.HasCokernels", needs := [K0 + 3, K0 + 5], prop := true },  -- K0 + 21
  { name := w!"binary biproducts", lean := w!"CategoryTheory.Limits.HasBinaryBiproducts", needs := [K0 + 3, K0 + 5], prop := true },  -- K0 + 22
  { name := w!"finite biproducts", lean := w!"CategoryTheory.Limits.HasFiniteBiproducts", needs := [K0 + 3, K0 + 5], prop := true },  -- K0 + 23
  { name := w!"filtered category", lean := w!"CategoryTheory.IsFiltered", needs := [K0 + 3], prop := true },  -- K0 + 24
  { name := w!"cofiltered category", lean := w!"CategoryTheory.IsCofiltered", needs := [K0 + 3], prop := true },  -- K0 + 25
  { name := w!"binary products", lean := w!"CategoryTheory.Limits.HasBinaryProducts", needs := [K0 + 3], prop := true },  -- K0 + 26
  { name := w!"binary coproducts", lean := w!"CategoryTheory.Limits.HasBinaryCoproducts", needs := [K0 + 3], prop := true },  -- K0 + 27
  { name := w!"limits", lean := w!"CategoryTheory.Limits.HasLimits", needs := [K0 + 3], prop := true },  -- K0 + 28
  { name := w!"colimits", lean := w!"CategoryTheory.Limits.HasColimits", needs := [K0 + 3], prop := true },  -- K0 + 29
  { name := w!"images", lean := w!"CategoryTheory.Limits.HasImages", needs := [K0 + 3], prop := true },  -- K0 + 30
  { name := w!"balanced category", lean := w!"CategoryTheory.Balanced", needs := [K0 + 3], prop := true },  -- K0 + 31
  { name := w!"enough injectives", lean := w!"CategoryTheory.EnoughInjectives", needs := [K0 + 3], prop := true },  -- K0 + 32
  { name := w!"enough projectives", lean := w!"CategoryTheory.EnoughProjectives", needs := [K0 + 3], prop := true },  -- K0 + 33
  { name := w!"idempotent complete category", lean := w!"CategoryTheory.IsIdempotentComplete", needs := [K0 + 3], prop := true },  -- K0 + 34
  { name := w!"braided category", lean := w!"CategoryTheory.BraidedCategory", needs := [K0 + 3, K0 + 7] },  -- K0 + 35
  { name := w!"symmetric category", lean := w!"CategoryTheory.SymmetricCategory", needs := [K0 + 3, K0 + 7], gives := [K0 + 35] },  -- K0 + 36
  { name := w!"monoidal closed category", lean := w!"CategoryTheory.MonoidalClosed", needs := [K0 + 3, K0 + 7] },  -- K0 + 37
  { name := w!"additive tensor product", lean := w!"CategoryTheory.MonoidalPreadditive", needs := [K0 + 3, K0 + 6, K0 + 7], prop := true },  -- K0 + 38
  { name := w!"filtered or empty category", lean := w!"CategoryTheory.IsFilteredOrEmpty", needs := [K0 + 3], prop := true },  -- K0 + 39
  { name := w!"cofiltered or empty category", lean := w!"CategoryTheory.IsCofilteredOrEmpty", needs := [K0 + 3], prop := true },  -- K0 + 40
  { name := w!"finitary extensive category", lean := w!"CategoryTheory.FinitaryExtensive", needs := [K0 + 3], prop := true },  -- K0 + 41
  { name := w!"preregular category", lean := w!"CategoryTheory.Preregular", needs := [K0 + 3], prop := true },  -- K0 + 42
  { name := w!"cartesian monoidal category", lean := w!"CategoryTheory.CartesianMonoidalCategory", needs := [K0 + 3], gives := [K0 + 7] },  -- K0 + 43
  { name := w!"locally small", lean := w!"Leanify.Types.LocallySmallOf", needs := [K0 + 3], prop := true },  -- K0 + 44
  { name := w!"with coproducts", lean := w!"Leanify.Types.HasCoproductsOf", needs := [K0 + 3], prop := true },  -- K0 + 45
  { name := w!"with products", lean := w!"Leanify.Types.HasProductsOf", needs := [K0 + 3], prop := true },  -- K0 + 46
  { name := w!"galois", lean := w!"CategoryTheory.GaloisCategory", needs := [K0 + 3], prop := true },  -- K0 + 47
  { name := w!"with countable products", lean := w!"CategoryTheory.Limits.HasCountableProducts", needs := [K0 + 3], prop := true },  -- K0 + 48
  { name := w!"with countable coproducts", lean := w!"CategoryTheory.Limits.HasCountableCoproducts", needs := [K0 + 3], prop := true },  -- K0 + 49
  { name := w!"with filtered colimits", lean := w!"CategoryTheory.Limits.HasFilteredColimits", needs := [K0 + 3], prop := true },  -- K0 + 50
  { name := w!"with cofiltered limits", lean := w!"CategoryTheory.Limits.HasCofilteredLimits", needs := [K0 + 3], prop := true },  -- K0 + 51
  { name := w!"with homology", lean := w!"CategoryTheory.CategoryWithHomology", needs := [K0 + 3, K0 + 5], prop := true },  -- K0 + 52
  { name := w!"connected", lean := w!"CategoryTheory.IsConnected", needs := [K0 + 3], prop := true },  -- K0 + 53
  { name := w!"initially small", lean := w!"Leanify.Types.InitiallySmallOf", needs := [K0 + 3], prop := true },  -- K0 + 54
  { name := w!"essentially small", lean := w!"Leanify.Types.EssentiallySmallOf", needs := [K0 + 3], prop := true },  -- K0 + 55
  { name := w!"with a separator and exact filtered colimits", lean := w!"Leanify.Types.IsGrothendieckAbelianOf", needs := [K0 + 3, K0 + 8], prop := true },  -- K0 + 56
  { name := w!"pre-galois", lean := w!"CategoryTheory.PreGaloisCategory", needs := [K0 + 3], prop := true },  -- K0 + 57
  { name := w!"with strict initial objects", lean := w!"CategoryTheory.Limits.HasStrictInitialObjects", needs := [K0 + 3], prop := true },  -- K0 + 58
  { name := w!"precoherent", lean := w!"CategoryTheory.Precoherent", needs := [K0 + 3], prop := true },  -- K0 + 59
  { name := w!"finitary pre-extensive", lean := w!"CategoryTheory.FinitaryPreExtensive", needs := [K0 + 3], prop := true },  -- K0 + 60
  { name := w!"with countably many objects and morphisms", lean := w!"CategoryTheory.CountableCategory", needs := [K0 + 3], prop := true },  -- K0 + 61
  { name := w!"with subobject classifier", lean := w!"CategoryTheory.HasSubobjectClassifier", needs := [K0 + 3], prop := true },  -- K0 + 62
  { name := w!"with strong epi-mono factorisations", lean := w!"CategoryTheory.Limits.HasStrongEpiMonoFactorisations", needs := [K0 + 3], prop := true },  -- K0 + 63
  { name := w!"finally small", lean := w!"Leanify.Types.FinallySmallOf", needs := [K0 + 3], prop := true },  -- K0 + 64
  { name := w!"with separator", lean := w!"CategoryTheory.HasSeparator", needs := [K0 + 3], prop := true },  -- K0 + 65
  { name := w!"preconnected", lean := w!"CategoryTheory.IsPreconnected", needs := [K0 + 3], prop := true },  -- K0 + 66
  { name := w!"with monic coproduct inclusions", lean := w!"CategoryTheory.Limits.MonoCoprod", needs := [K0 + 3], prop := true },  -- K0 + 67
  { name := w!"adhesive", lean := w!"CategoryTheory.Adhesive", needs := [K0 + 3], prop := true },  -- K0 + 68
  { name := w!"with strict terminal objects", lean := w!"CategoryTheory.Limits.HasStrictTerminalObjects", needs := [K0 + 3], prop := true },  -- K0 + 69
  { name := w!"accessible", lean := w!"Leanify.Types.IsAccessibleCategoryOf", needs := [K0 + 3], prop := true },  -- K0 + 70
  { name := w!"with normal epimorphisms", lean := w!"CategoryTheory.IsNormalEpiCategory", needs := [K0 + 3, K0 + 5], prop := true },  -- K0 + 71
  { name := w!"with normal monomorphisms", lean := w!"CategoryTheory.IsNormalMonoCategory", needs := [K0 + 3, K0 + 5], prop := true },  -- K0 + 72
  { name := w!"with monic morphisms from the initial object", lean := w!"CategoryTheory.Limits.InitialMonoClass", needs := [K0 + 3], prop := true },  -- K0 + 73
  { name := w!"regular", lean := w!"CategoryTheory.Regular", needs := [K0 + 3], prop := true },  -- K0 + 74
  { name := w!"discrete", lean := w!"CategoryTheory.IsDiscrete", needs := [K0 + 3], prop := true },  -- K0 + 75
  { name := w!"sifted", lean := w!"CategoryTheory.IsSifted", needs := [K0 + 3], prop := true },  -- K0 + 76
  { name := w!"with all morphisms invertible", lean := w!"CategoryTheory.IsGroupoid", needs := [K0 + 3], prop := true },  -- K0 + 77
  { name := w!"with coseparator", lean := w!"CategoryTheory.HasCoseparator", needs := [K0 + 3], prop := true },  -- K0 + 78
  { name := w!"with reflexive coequalizers", lean := w!"CategoryTheory.Limits.HasReflexiveCoequalizers", needs := [K0 + 3], prop := true },  -- K0 + 79
  { name := w!"with wide pullbacks", lean := w!"Leanify.Types.HasWidePullbacksOf", needs := [K0 + 3], prop := true },  -- K0 + 80
  { name := w!"with strong epimorphisms", lean := w!"CategoryTheory.StrongEpiCategory", needs := [K0 + 3], prop := true },  -- K0 + 81
  { name := w!"with detector", lean := w!"CategoryTheory.HasDetector", needs := [K0 + 3], prop := true },  -- K0 + 82
  { name := w!"with coreflexive equalizers", lean := w!"CategoryTheory.Limits.HasCoreflexiveEqualizers", needs := [K0 + 3], prop := true },  -- K0 + 83
  { name := w!"skeletal", lean := w!"Leanify.Types.SkeletalOf", needs := [K0 + 3], prop := true },  -- K0 + 84
  { name := w!"with codetector", lean := w!"CategoryTheory.HasCodetector", needs := [K0 + 3], prop := true },  -- K0 + 85
  { name := w!"with regular epimorphisms", lean := w!"CategoryTheory.IsRegularEpiCategory", needs := [K0 + 3], prop := true },  -- K0 + 86
  { name := w!"with finite wide pullbacks", lean := w!"CategoryTheory.Limits.HasFiniteWidePullbacks", needs := [K0 + 3], prop := true },  -- K0 + 87
  { name := w!"with finite wide pushouts", lean := w!"CategoryTheory.Limits.HasFiniteWidePushouts", needs := [K0 + 3], prop := true },  -- K0 + 88
  { name := w!"with regular monomorphisms", lean := w!"CategoryTheory.IsRegularMonoCategory", needs := [K0 + 3], prop := true },  -- K0 + 89
  { name := w!"with split epimorphisms", lean := w!"CategoryTheory.SplitEpiCategory", needs := [K0 + 3], prop := true },  -- K0 + 90
  { name := w!"with countable limits", lean := w!"CategoryTheory.Limits.HasCountableLimits", needs := [K0 + 3], prop := true },  -- K0 + 91
  { name := w!"locally presentable", lean := w!"Leanify.Types.IsLocallyPresentableOf", needs := [K0 + 3], prop := true },  -- K0 + 92
  { name := w!"finitely accessible", lean := w!"Leanify.Types.IsFinitelyAccessibleCategoryOf", needs := [K0 + 3], prop := true },  -- K0 + 93
  { name := w!"with countable colimits", lean := w!"CategoryTheory.Limits.HasCountableColimits", needs := [K0 + 3], prop := true },  -- K0 + 94
  { name := w!"with wide pushouts", lean := w!"Leanify.Types.HasWidePushoutsOf", needs := [K0 + 3], prop := true },  -- K0 + 95
  { name := w!"with split monomorphisms", lean := w!"CategoryTheory.SplitMonoCategory", needs := [K0 + 3], prop := true },  -- K0 + 96
  { name := w!"sifted-or-empty", lean := w!"CategoryTheory.IsSiftedOrEmpty", needs := [K0 + 3], prop := true },  -- K0 + 97
  { name := w!"with weak kernels", lean := w!"CategoryTheory.Limits.HasWeakKernels", needs := [K0 + 3, K0 + 5], prop := true },  -- K0 + 98
  { name := w!"with strong monomorphisms", lean := w!"CategoryTheory.StrongMonoCategory", needs := [K0 + 3], prop := true },  -- K0 + 99
  { name := w!"artinian", lean := w!"Leanify.Types.ArtinianOf", needs := [K0 + 3], prop := true },  -- K0 + 100
  { name := w!"with weak equalizers", lean := w!"CategoryTheory.Limits.HasWeakEqualizers", needs := [K0 + 3], prop := true },  -- K0 + 101
  { name := w!"noetherian", lean := w!"Leanify.Types.NoetherianOf", needs := [K0 + 3], prop := true },  -- K0 + 102
  { name := w!"with wide equalizers", lean := w!"Leanify.Types.HasWideEqualizersOf", needs := [K0 + 3], prop := true },  -- K0 + 103
  { name := w!"with disjoint binary coproducts", lean := w!"CategoryTheory.Limits.BinaryCoproductsDisjoint", needs := [K0 + 3], prop := true },  -- K0 + 104
  { name := w!"with weak pullbacks", lean := w!"CategoryTheory.Limits.HasWeakPullbacks", needs := [K0 + 3], prop := true },  -- K0 + 105
  { name := w!"with wide coequalizers", lean := w!"Leanify.Types.HasWideCoequalizersOf", needs := [K0 + 3], prop := true },  -- K0 + 106
  { name := w!"locally finitely presentable", lean := w!"Leanify.Types.IsLocallyFinitelyPresentableOf", needs := [K0 + 3], prop := true },  -- K0 + 107
  { name := w!"with projective resolutions", lean := w!"CategoryTheory.HasProjectiveResolutions", needs := [K0 + 3, K0 + 9, K0 + 5], prop := true },  -- K0 + 108
  { name := w!"with injective resolutions", lean := w!"CategoryTheory.HasInjectiveResolutions", needs := [K0 + 3, K0 + 9, K0 + 5], prop := true },  -- K0 + 109
  { name := w!"well-powered", lean := w!"Leanify.Types.WellPoweredOf", needs := [K0 + 3, K0 + 44], prop := true },  -- K0 + 110
  { name := w!"with tensor product distributing over coproducts on the left", lean := w!"CategoryTheory.IsMonoidalLeftDistrib", needs := [K0 + 3, K0 + 7, K0 + 27], prop := true },  -- K0 + 111
  { name := w!"with tensor product distributing over coproducts on the right", lean := w!"CategoryTheory.IsMonoidalRightDistrib", needs := [K0 + 3, K0 + 7, K0 + 27], prop := true },  -- K0 + 112
  { name := w!"with pullbacks of coproduct inclusions", lean := w!"CategoryTheory.HasPullbacksOfInclusions", needs := [K0 + 3, K0 + 27], prop := true },  -- K0 + 113
  { name := w!"with image maps", lean := w!"CategoryTheory.Limits.HasImageMaps", needs := [K0 + 3, K0 + 30], prop := true },  -- K0 + 114
  { name := w!"with exact countable products", lean := w!"CategoryTheory.CountableAB4Star", needs := [K0 + 3, K0 + 48], prop := true },  -- K0 + 115
  { name := w!"with tensor product distributing over coproducts", lean := w!"CategoryTheory.IsMonoidalDistrib", needs := [K0 + 3, K0 + 7, K0 + 27], prop := true },  -- K0 + 116
  { name := w!"with strong epi images", lean := w!"CategoryTheory.Limits.HasStrongEpiImages", needs := [K0 + 3, K0 + 30], prop := true },  -- K0 + 117
  { name := w!"with exact countable coproducts", lean := w!"CategoryTheory.CountableAB4", needs := [K0 + 3, K0 + 49], prop := true },  -- K0 + 118
  { name := w!"with exact filtered colimits", lean := w!"CategoryTheory.AB5", needs := [K0 + 3, K0 + 50], prop := true },  -- K0 + 119
  { name := w!"with exact coproducts", lean := w!"Leanify.Types.AB4Of", needs := [K0 + 3, K0 + 45], prop := true },  -- K0 + 120
  { name := w!"with exact products", lean := w!"Leanify.Types.AB4StarOf", needs := [K0 + 3, K0 + 46], prop := true },  -- K0 + 121
  { name := w!"with distributive cartesian product", lean := w!"CategoryTheory.IsCartesianDistributive", needs := [K0 + 3, K0 + 43, K0 + 27], prop := true },  -- K0 + 122
  { name := w!"with exact cofiltered limits", lean := w!"CategoryTheory.AB5Star", needs := [K0 + 3, K0 + 51], prop := true },  -- K0 + 123
  { name := w!"groupoid", lean := w!"Leanify.Types.SmallGroupoid", gives := [K0 + 3] },  -- K0 + 124
  { name := w!"semicartesian monoidal category", lean := w!"CategoryTheory.SemiCartesianMonoidalCategory", needs := [K0 + 3], gives := [K0 + 7] },  -- K0 + 125
  { name := w!"right rigid category", lean := w!"CategoryTheory.RightRigidCategory", needs := [K0 + 3, K0 + 7] },  -- K0 + 126
  { name := w!"left rigid category", lean := w!"CategoryTheory.LeftRigidCategory", needs := [K0 + 3, K0 + 7] },  -- K0 + 127
  { name := w!"rigid category", lean := w!"CategoryTheory.RigidCategory", needs := [K0 + 3, K0 + 7], gives := [K0 + 126, K0 + 127] },  -- K0 + 128
  { name := w!"copy-discard category", lean := w!"CategoryTheory.CopyDiscardCategory", needs := [K0 + 3, K0 + 7], gives := [K0 + 36] },  -- K0 + 129
  { name := w!"markov category", lean := w!"CategoryTheory.MarkovCategory", needs := [K0 + 3, K0 + 7], gives := [K0 + 129] },  -- K0 + 130
  { name := w!"positive category", lean := w!"CategoryTheory.PositiveCategory", needs := [K0 + 3, K0 + 7], gives := [K0 + 130] },  -- K0 + 131
  { name := w!"fibrations", lean := w!"HomotopicalAlgebra.CategoryWithFibrations", needs := [K0 + 3] },  -- K0 + 132
  { name := w!"cofibrations", lean := w!"HomotopicalAlgebra.CategoryWithCofibrations", needs := [K0 + 3] },  -- K0 + 133
  { name := w!"weak equivalences", lean := w!"HomotopicalAlgebra.CategoryWithWeakEquivalences", needs := [K0 + 3] },  -- K0 + 134
  { name := w!"model category", lean := w!"HomotopicalAlgebra.ModelCategory", needs := [K0 + 3], gives := [K0 + 132, K0 + 133, K0 + 134] },  -- K0 + 135
  { name := w!"finite category", lean := w!"CategoryTheory.FinCategory", needs := [K0 + 3] },  -- K0 + 136
  { name := w!"nonpreadditive abelian category", lean := w!"CategoryTheory.NonPreadditiveAbelian", needs := [K0 + 3], gives := [K0 + 5] },  -- K0 + 137
  { name := w!"continuous additive translations", lean := w!"ContinuousConstVAdd", args := [.par 1], needs := [13, SegB1.K0 + 54], argNeeds := [167], prop := true },  -- K0 + 138
  { name := w!"measurable additive translations", lean := w!"MeasurableConstVAdd", args := [.par 1], needs := [85, SegB1.K0 + 54], argNeeds := [167], prop := true },  -- K0 + 139
  { name := w!"measurable translations", lean := w!"MeasurableConstSMul", args := [.par 1], needs := [85, 178], argNeeds := [4], prop := true },  -- K0 + 140
  { name := w!"decomposition monoid", lean := w!"DecompositionMonoid", needs := [3], prop := true },  -- K0 + 141
  { name := w!"graded order", lean := w!"GradeOrder", args := [.par 1], needs := [32], argNeeds := [32] },  -- K0 + 142
  { name := w!"min-graded order", lean := w!"GradeMinOrder", args := [.par 1], needs := [32], argNeeds := [32], gives := [K0 + 142] },  -- K0 + 143
  { name := w!"max-graded order", lean := w!"GradeMaxOrder", args := [.par 1], needs := [32], argNeeds := [32], gives := [K0 + 142] },  -- K0 + 144
  { name := w!"bounded-graded order", lean := w!"GradeBoundedOrder", args := [.par 1], needs := [32], argNeeds := [32], gives := [K0 + 142] },  -- K0 + 145
  { name := w!"linear category", lean := w!"CategoryTheory.Linear", args := [.par 1], needs := [K0 + 3, K0 + 6], argNeeds := [142] },  -- K0 + 146
  { name := w!"shifted category", lean := w!"Leanify.Types.HasShiftBy", args := [.par 1], needs := [K0 + 3], argNeeds := [167] },  -- K0 + 147
  { name := w!"enriched category", lean := w!"CategoryTheory.EnrichedCategory", args := [.par 1], needs := [], argNeeds := [K0 + 3, K0 + 7] }]  -- K0 + 148
-- «SegA4: constants» `(type, TeX name, Lean name, the classes it needs)`
def table1 : List (Ty × Codes × Codes × List Ty) := [
  -- (constants that need a property of the type, `IsDomain`, `Nonempty`, `WellFoundedLT`:
  -- read where a binder or a hypothesis of the sentence states it)
  (POL ⟶ P, w!"\\operatorname{cont}", w!"Leanify.Types.contentOf", [cls 11, cls 459]),            -- C0 + 0
  (POL ⟶ POL, w!"\\operatorname{pp}", w!"Leanify.Types.primPartOf", [cls 11, cls 459]),          -- C0 + 1
  (P ⟶ P, w!"\\operatorname{rad}", w!"Leanify.Types.elemRadicalOf", [cls 11, cls 458, cls 53]),          -- C0 + 2
  (PQ ⟶ P, w!"\\operatorname{argmin}", w!"Leanify.Types.argminOf", [cls 20, cls 31 Q, cls 141 Q]),       -- C0 + 3
  (Q ⟶ P ⟶ .real, w!"\\operatorname{per}", w!"Leanify.Types.periodOf", [cls 4 Q, clsOver 178 Q]),        -- C0 + 4
  (Q ⟶ PQ ⟶ SP ⟶ P, w!"\\operatorname{invFunOn}", w!"Leanify.Types.invFunOnOf", [cls 20]),               -- C0 + 5
  (P ⟶ P ⟶ P, w!"\\operatorname{gcd}", w!"Leanify.Types.bezoutGcdOf", [cls 11, cls 118]),               -- C0 + 6
  -- (families: maps of the elements of a set of indices `P`; of subsets of `Q`, `P ⟶ SQ`)
  ((P ⟶ SQ) ⟶ .prop, w!"\\operatorname{PairwiseDisjoint}", w!"Leanify.Types.PairwiseDisjointFam", []),  -- C0 + 7
  ((P ⟶ SQ) ⟶ .prop, w!"\\operatorname{LocallyFinite}", w!"Leanify.Types.LocallyFiniteFam", [cls 13 Q]), -- C0 + 8
  (PQ ⟶ .prop, w!"\\operatorname{Directed}", w!"Leanify.Types.DirectedFam", [cls 32 Q]),               -- C0 + 9
  (PQ ⟶ .prop, w!"\\operatorname{iSupIndep}", w!"Leanify.Types.SupIndepFam", [cls 83 Q]),             -- C0 + 10
  -- (sets of subsets)
  ((SP ⟶ .prop) ⟶ .prop, w!"\\operatorname{IsTopologicalBasis}", w!"Leanify.Types.IsTopologicalBasisOf", [cls 13]), -- C0 + 11
  ((SP ⟶ .prop) ⟶ .prop, w!"\\operatorname{IsPiSystem}", w!"Leanify.Types.IsPiSystemOf", []),          -- C0 + 12
  (SP ⟶ (SP ⟶ .prop), w!"\\mathcal{P}", w!"Leanify.Types.powersetOf", []),                             -- C0 + 13
  ((SP ⟶ .prop) ⟶ .prop, w!"\\operatorname{IsSetSemiring}", w!"Leanify.Types.IsSetSemiringOf", []),    -- C0 + 14
  ((SP ⟶ .prop) ⟶ .prop, w!"\\operatorname{IsSetRing}", w!"Leanify.Types.IsSetRingOf", []),             -- C0 + 15
  -- (verbs)
  (P ⟶ P ⟶ .prop, w!"#1\\mid #2", w!"Leanify.Types.dvdOf", [cls 3]),                                   -- C0 + 16
  (P ⟶ P ⟶ .prop, w!"\\operatorname{Commute}", w!"Leanify.Types.commuteOf", [cls 0]),                     -- C0 + 17
  (SP ⟶ SQ ⟶ PQ ⟶ .prop, w!"\\operatorname{MapsTo}", w!"Leanify.Types.mapsToOf", []),                  -- C0 + 18
  -- (three types: a module `P` over a ring `Q` and over the ring `par 2` of the scalars of both)
  (.prop, w!"\\operatorname{IsScalarTower}", w!"Leanify.Types.IsScalarTowerOf",
    [cls 11 (.par 2), cls 10 Q, clsOver 37 (.par 2) Q, cls 24, clsOver 35 Q, clsOver 35 (.par 2)]),        -- C0 + 19
  (.prop, w!"\\operatorname{SMulCommClass}", w!"Leanify.Types.SMulCommOf",
    [cls 11 (.par 2), cls 10 Q, clsOver 37 (.par 2) Q, cls 24, clsOver 35 Q, clsOver 35 (.par 2)]),       -- C0 + 20
  -- (calculus of maps between normed spaces over a nontrivially normed field `par 2`)
  (PQ ⟶ P ⟶ .prop, w!"\\operatorname{DifferentiableAt}", w!"Leanify.Types.DiffAtOf", [cls 145 (.par 2), cls 26, clsOver 40 (.par 2), cls 26 Q, clsOver 40 (.par 2) Q]),              -- C0 + 21
  (PQ ⟶ SP ⟶ P ⟶ .prop, w!"\\operatorname{DifferentiableWithinAt}", w!"Leanify.Types.DiffWithinAtOf", [cls 145 (.par 2), cls 26, clsOver 40 (.par 2), cls 26 Q, clsOver 40 (.par 2) Q]), -- C0 + 22
  (PQ ⟶ SP ⟶ .prop, w!"\\operatorname{DifferentiableOn}", w!"Leanify.Types.DiffOnOf", [cls 145 (.par 2), cls 26, clsOver 40 (.par 2), cls 26 Q, clsOver 40 (.par 2) Q]),             -- C0 + 23
  (PQ ⟶ P ⟶ .prop, w!"\\operatorname{AnalyticAt}", w!"Leanify.Types.AnalyticAtOf", [cls 145 (.par 2), cls 26, clsOver 40 (.par 2), cls 26 Q, clsOver 40 (.par 2) Q]),               -- C0 + 24
  (PQ ⟶ SP ⟶ P ⟶ .prop, w!"\\operatorname{AnalyticWithinAt}", w!"Leanify.Types.AnalyticWithinAtOf", [cls 145 (.par 2), cls 26, clsOver 40 (.par 2), cls 26 Q, clsOver 40 (.par 2) Q]), -- C0 + 25
  (PQ ⟶ .prop, w!"\\operatorname{Differentiable}", w!"Leanify.Types.DiffOf", [cls 145 (.par 2), cls 26, clsOver 40 (.par 2), cls 26 Q, clsOver 40 (.par 2) Q]),                       -- C0 + 26
  (PQ ⟶ PQ ⟶ SP ⟶ .prop, w!"\\operatorname{EqOn}", w!"Leanify.Types.eqOnOf", []),                        -- C0 + 27
  (PQ ⟶ SP ⟶ P ⟶ Q, w!"\\operatorname{indicator}", w!"Leanify.Types.indicatorOf", [cls 7 Q]),            -- C0 + 28
  (PQ ⟶ SP ⟶ P ⟶ Q, w!"\\operatorname{mulIndicator}", w!"Leanify.Types.mulIndicatorOf", [cls 1 Q]),      -- C0 + 29
  -- (maps from a nontrivially normed field `P` to a normed space `Q` over it)
  (PQ ⟶ P ⟶ .prop, w!"\\operatorname{MeromorphicAt}", w!"Leanify.Types.MeromorphicAtOf", [cls 145, cls 26 Q, clsOver 40 P Q]),       -- C0 + 30
  (PQ ⟶ SP ⟶ .prop, w!"\\operatorname{MeromorphicOn}", w!"Leanify.Types.MeromorphicOnOf", [cls 145, cls 26 Q, clsOver 40 P Q]),      -- C0 + 31
  (PQ ⟶ .prop, w!"\\operatorname{Meromorphic}", w!"Leanify.Types.MeromorphicOf", [cls 145, cls 26 Q, clsOver 40 P Q]),               -- C0 + 32
  (PQ ⟶ SP ⟶ P ⟶ Q, w!"\\operatorname{derivWithin}", w!"Leanify.Types.derivWithinOf", [cls 145, cls 26 Q, clsOver 40 P Q]),          -- C0 + 33
  (PQ ⟶ Q ⟶ P ⟶ .prop, w!"\\operatorname{HasStrictDerivAt}", w!"Leanify.Types.HasStrictDerivAtOf", [cls 145, cls 26 Q, clsOver 40 P Q]), -- C0 + 34
  (PQ ⟶ SP ⟶ .prop, w!"\\operatorname{DiffContOnCl}", w!"Leanify.Types.DiffContOnClOf",
    [cls 145 (.par 2), cls 26, clsOver 40 (.par 2), cls 26 Q, clsOver 40 (.par 2) Q]),                      -- C0 + 35
  -- (families of vectors: maps of indices `P` into a module `Q` over the ring `par 2`)
  (PQ ⟶ .prop, w!"\\operatorname{LinearIndependent}", w!"Leanify.Types.LinIndepFam",
    [cls 10 (.par 2), cls 24 Q, clsOver 35 (.par 2) Q]),                                                    -- C0 + 36
  (PQ ⟶ SP ⟶ .prop, w!"\\operatorname{LinearIndepOn}", w!"Leanify.Types.LinIndepOnFam",
    [cls 10 (.par 2), cls 24 Q, clsOver 35 (.par 2) Q]),                                                    -- C0 + 37
  (PQ ⟶ .prop, w!"\\operatorname{iSupIndep}", w!"Leanify.Types.SupIndepFam", [cls 83 Q]),             -- C0 + 38
  (P ⟶ P ⟶ .prop, w!"\\operatorname{AddCommute}", w!"Leanify.Types.addCommuteOf", [cls 6]),           -- C0 + 39
  -- (categories; the morphisms are a sort indexed by their source and target, `guards` and
  -- `indexed` below)
  (cls (K0 + 4) ⟶ P ⟶ .prop, w!"\\operatorname{source}", w!"Leanify.Types.HomOf", [cls (K0 + 3)]),     -- C0 + 40
  (cls (K0 + 4) ⟶ cls (K0 + 4) ⟶ cls (K0 + 4), w!"#1\\circ #2", w!"Leanify.Types.compOf", [cls (K0 + 3)]), -- C0 + 41
  (P ⟶ cls (K0 + 4), w!"\\mathrm{id}", w!"Leanify.Types.idOf", [cls (K0 + 3)]),                       -- C0 + 42
  (cls (K0 + 4) ⟶ .prop, w!"\\operatorname{Mono}", w!"Leanify.Types.MonoOf", [cls (K0 + 3)]),          -- C0 + 43
  (cls (K0 + 4) ⟶ .prop, w!"\\operatorname{Epi}", w!"Leanify.Types.EpiOf", [cls (K0 + 3)]),            -- C0 + 44
  (cls (K0 + 4) ⟶ .prop, w!"\\operatorname{IsIso}", w!"Leanify.Types.IsIsoOf", [cls (K0 + 3)]),         -- C0 + 45
  (cls (K0 + 4) ⟶ P ⟶ .prop, w!"\\operatorname{target}", w!"Leanify.Types.HomOf", [cls (K0 + 3)]),     -- C0 + 46
  (P ⟶ P ⟶ P, w!"#1\\times #2", w!"Leanify.Types.prodObjOf", [cls (K0 + 3), cls (K0 + 26)]),  -- C0 + 47
  (P ⟶ P ⟶ P, w!"#1\\sqcup #2", w!"Leanify.Types.coprodObjOf", [cls (K0 + 3), cls (K0 + 27)]),  -- C0 + 48
  (P ⟶ P ⟶ P, w!"#1\\oplus #2", w!"Leanify.Types.biprodObjOf", [cls (K0 + 3), cls (K0 + 5), cls (K0 + 22)]),  -- C0 + 49
  (P ⟶ P ⟶ P, w!"#1\\otimes #2", w!"Leanify.Types.tensorObjOf", [cls (K0 + 3), cls (K0 + 7)]),  -- C0 + 50
  (SP ⟶ P, w!"\\operatorname{unit}", w!"Leanify.Types.tensorUnitOf", [cls (K0 + 3), cls (K0 + 7)]),  -- C0 + 51
  (SP ⟶ P, w!"\\operatorname{terminal}", w!"Leanify.Types.terminalObjOf", [cls (K0 + 3), cls (K0 + 13)]),  -- C0 + 52
  (SP ⟶ P, w!"\\operatorname{initial}", w!"Leanify.Types.initialObjOf", [cls (K0 + 3), cls (K0 + 12)]),  -- C0 + 53
  (P ⟶ .prop, w!"\\operatorname{IsZero}", w!"Leanify.Types.IsZeroObj", [cls (K0 + 3)]),  -- C0 + 54
  (P ⟶ .prop, w!"\\operatorname{Projective}", w!"Leanify.Types.ProjectiveObj", [cls (K0 + 3)]),  -- C0 + 55
  (P ⟶ .prop, w!"\\operatorname{Injective}", w!"Leanify.Types.InjectiveObj", [cls (K0 + 3)]),  -- C0 + 56
  (P ⟶ .prop, w!"\\operatorname{Simple}", w!"Leanify.Types.SimpleObj", [cls (K0 + 3), cls (K0 + 5)]),  -- C0 + 57
  (P ⟶ .prop, w!"\\operatorname{IsSeparator}", w!"Leanify.Types.IsSeparatorObj", [cls (K0 + 3)]),  -- C0 + 58
  (P ⟶ .prop, w!"\\operatorname{IsCoseparator}", w!"Leanify.Types.IsCoseparatorObj", [cls (K0 + 3)]),  -- C0 + 59
  (P ⟶ .prop, w!"\\operatorname{PreGaloisIsConnected}", w!"Leanify.Types.PreGaloisIsConnectedObj", [cls (K0 + 3)]),  -- C0 + 60
  (P ⟶ .prop, w!"\\operatorname{IsSubterminal}", w!"Leanify.Types.IsSubterminalObj", [cls (K0 + 3)]),  -- C0 + 61
  (P ⟶ .prop, w!"\\operatorname{IsFinitelyPresentable}", w!"Leanify.Types.IsFinitelyPresentableObj", [cls (K0 + 3)]),  -- C0 + 62
  (P ⟶ .prop, w!"\\operatorname{IsArtinianObject}", w!"Leanify.Types.IsArtinianObjectObj", [cls (K0 + 3)]),  -- C0 + 63
  (P ⟶ .prop, w!"\\operatorname{IsDetector}", w!"Leanify.Types.IsDetectorObj", [cls (K0 + 3)]),  -- C0 + 64
  (P ⟶ .prop, w!"\\operatorname{IsCodetector}", w!"Leanify.Types.IsCodetectorObj", [cls (K0 + 3)]),  -- C0 + 65
  (P ⟶ .prop, w!"\\operatorname{IsNoetherianObject}", w!"Leanify.Types.IsNoetherianObjectObj", [cls (K0 + 3)]),  -- C0 + 66
  (P ⟶ .prop, w!"\\operatorname{InternallyProjective}", w!"Leanify.Types.InternallyProjectiveObj", [cls (K0 + 3), cls (K0 + 7), cls (K0 + 37)]),  -- C0 + 67
  (P ⟶ .prop, w!"\\operatorname{IsPresentable}", w!"Leanify.Types.IsPresentableObj", [cls (K0 + 3)]),  -- C0 + 68
  (P ⟶ .prop, w!"\\operatorname{PreGaloisIsGalois}", w!"Leanify.Types.PreGaloisIsGaloisObj", [cls (K0 + 3), cls (K0 + 47)]),  -- C0 + 69
  (P ⟶ .prop, w!"\\operatorname{HasInjectiveResolution}", w!"Leanify.Types.HasInjectiveResolutionObj", [cls (K0 + 3), cls (K0 + 9), cls (K0 + 5)]),  -- C0 + 70
  (P ⟶ .prop, w!"\\operatorname{HasProjectiveResolution}", w!"Leanify.Types.HasProjectiveResolutionObj", [cls (K0 + 3), cls (K0 + 9), cls (K0 + 5)]),  -- C0 + 71
  (P ⟶ .prop, w!"\\operatorname{Indecomposable}", w!"Leanify.Types.IndecomposableObj", [cls (K0 + 3), cls (K0 + 5), cls (K0 + 22)]),  -- C0 + 72
  (P ⟶ .prop, w!"\\operatorname{IsFibrant}", w!"Leanify.Types.IsFibrantObj", [cls (K0 + 3), cls (K0 + 132), cls (K0 + 13)]),  -- C0 + 73
  (P ⟶ .prop, w!"\\operatorname{IsCofibrant}", w!"Leanify.Types.IsCofibrantObj", [cls (K0 + 3), cls (K0 + 133), cls (K0 + 12)]),  -- C0 + 74
  (P ⟶ P ⟶ .prop, w!"\\operatorname{IsIsomorphic}", w!"Leanify.Types.IsIsomorphicObj", [cls (K0 + 3)]),  -- C0 + 75
  (P ⟶ P ⟶ .prop, w!"\\operatorname{Zag}", w!"Leanify.Types.ZagObj", [cls (K0 + 3)]),  -- C0 + 76
  (P ⟶ P ⟶ .prop, w!"\\operatorname{Zigzag}", w!"Leanify.Types.ZigzagObj", [cls (K0 + 3)]),  -- C0 + 77
  (P ⟶ P ⟶ .prop, w!"\\operatorname{HasBinaryProduct}", w!"Leanify.Types.HasBinaryProductObj", [cls (K0 + 3)]),  -- C0 + 78
  (P ⟶ P ⟶ .prop, w!"\\operatorname{HasBinaryCoproduct}", w!"Leanify.Types.HasBinaryCoproductObj", [cls (K0 + 3)]),  -- C0 + 79
  (P ⟶ P ⟶ .prop, w!"\\operatorname{HasBinaryBiproduct}", w!"Leanify.Types.HasBinaryBiproductObj", [cls (K0 + 3), cls (K0 + 5)]),  -- C0 + 80
  (P ⟶ P ⟶ .prop, w!"\\operatorname{BinaryCoproductDisjoint}", w!"Leanify.Types.BinaryCoproductDisjointObj", [cls (K0 + 3)]),  -- C0 + 81
  (.real ⟶ P ⟶ .prop, w!"\\operatorname{HasProjectiveDimensionLT}", w!"Leanify.Types.ProjDimLTObj", [cls (K0 + 3), cls (K0 + 8)]),  -- C0 + 82
  (.real ⟶ P ⟶ .prop, w!"\\operatorname{HasProjectiveDimensionLE}", w!"Leanify.Types.ProjDimLEObj", [cls (K0 + 3), cls (K0 + 8)]),  -- C0 + 83
  (.real ⟶ P ⟶ .prop, w!"\\operatorname{HasInjectiveDimensionLT}", w!"Leanify.Types.InjDimLTObj", [cls (K0 + 3), cls (K0 + 8)]),  -- C0 + 84
  (.real ⟶ P ⟶ .prop, w!"\\operatorname{HasInjectiveDimensionLE}", w!"Leanify.Types.InjDimLEObj", [cls (K0 + 3), cls (K0 + 8)]),  -- C0 + 85
  (SP ⟶ P, w!"\\operatorname{separator}", w!"Leanify.Types.separatorOf", [cls (K0 + 3), cls (K0 + 65)]),  -- C0 + 86
  (SP ⟶ P, w!"\\operatorname{coseparator}", w!"Leanify.Types.coseparatorOf", [cls (K0 + 3), cls (K0 + 78)]),  -- C0 + 87
  (SP ⟶ P, w!"\\operatorname{detector}", w!"Leanify.Types.detectorOf", [cls (K0 + 3), cls (K0 + 82)]),  -- C0 + 88
  (SP ⟶ P, w!"\\operatorname{codetector}", w!"Leanify.Types.codetectorOf", [cls (K0 + 3), cls (K0 + 85)]),  -- C0 + 89
  (SP ⟶ P, w!"\\operatorname{omega}", w!"Leanify.Types.omegaOf", [cls (K0 + 3), cls (K0 + 62)]),  -- C0 + 90
  (SP ⟶ P, w!"\\operatorname{omega0}", w!"Leanify.Types.omega0Of", [cls (K0 + 3), cls (K0 + 62)]),  -- C0 + 91
  (P ⟶ P ⟶ P, w!"\\operatorname{filteredMax}", w!"Leanify.Types.filteredMaxOf", [cls (K0 + 3), cls (K0 + 39)]),  -- C0 + 92
  (P ⟶ P ⟶ P, w!"\\operatorname{cofilteredMin}", w!"Leanify.Types.cofilteredMinOf", [cls (K0 + 3), cls (K0 + 40)]),  -- C0 + 93
  (P ⟶ P ⟶ P ⟶ P, w!"\\operatorname{filteredMax3}", w!"Leanify.Types.filteredMax3Of", [cls (K0 + 3), cls (K0 + 39)]),  -- C0 + 94
  (P ⟶ P, w!"\\operatorname{injectiveUnder}", w!"Leanify.Types.injectiveUnderOf", [cls (K0 + 3), cls (K0 + 32)]),  -- C0 + 95
  (P ⟶ P, w!"\\operatorname{projectiveOver}", w!"Leanify.Types.projectiveOverOf", [cls (K0 + 3), cls (K0 + 33)]),  -- C0 + 96
  (PQ ⟶ Q, w!"\\operatorname{sigmaObj}", w!"Leanify.Types.sigmaObjOf", [cls (K0 + 3) Q, cls (K0 + 45) Q]),  -- C0 + 97
  (PQ ⟶ Q, w!"\\operatorname{piObj}", w!"Leanify.Types.piObjOf", [cls (K0 + 3) Q, cls (K0 + 46) Q]),  -- C0 + 98
  (PQ ⟶ Q, w!"\\operatorname{biproductObj}", w!"Leanify.Types.biproductObjOf", [cls (K0 + 3) Q, cls (K0 + 5) Q, cls (K0 + 23) Q, cls 21]),  -- C0 + 99
  (PQ ⟶ .prop, w!"\\operatorname{HasCoproduct}", w!"Leanify.Types.HasCoproductFam", [cls (K0 + 3) Q]),  -- C0 + 100
  (PQ ⟶ .prop, w!"\\operatorname{HasProduct}", w!"Leanify.Types.HasProductFam", [cls (K0 + 3) Q]),  -- C0 + 101
  (PQ ⟶ .prop, w!"\\operatorname{HasBiproduct}", w!"Leanify.Types.HasBiproductFam", [cls (K0 + 3) Q, cls (K0 + 5) Q]),  -- C0 + 102
  (PQ ⟶ .prop, w!"\\operatorname{CoproductDisjoint}", w!"Leanify.Types.CoproductDisjointFam", [cls (K0 + 3) Q]),  -- C0 + 103
  (PQ ⟶ .prop, w!"\\operatorname{HomOrthogonal}", w!"Leanify.Types.HomOrthogonalFam", [cls (K0 + 3) Q]),  -- C0 + 104
  (.prop, w!"\\operatorname{HasLimitsOfShape}", w!"Leanify.Types.HasLimitsOfShapeRel", [cls (K0 + 3), cls (K0 + 3) Q]),  -- C0 + 105
  (.prop, w!"\\operatorname{HasColimitsOfShape}", w!"Leanify.Types.HasColimitsOfShapeRel", [cls (K0 + 3), cls (K0 + 3) Q]),  -- C0 + 106
  (.prop, w!"\\operatorname{HasWeakLimitsOfShape}", w!"Leanify.Types.HasWeakLimitsOfShapeRel", [cls (K0 + 3), cls (K0 + 3) Q]),  -- C0 + 107
  (SQ ⟶ .prop, w!"\\operatorname{HasProductsOfShape}", w!"Leanify.Types.HasProductsOfShapeRel", [cls (K0 + 3)]),  -- C0 + 108
  (SQ ⟶ .prop, w!"\\operatorname{HasCoproductsOfShape}", w!"Leanify.Types.HasCoproductsOfShapeRel", [cls (K0 + 3)]),  -- C0 + 109
  (SQ ⟶ .prop, w!"\\operatorname{HasBiproductsOfShape}", w!"Leanify.Types.HasBiproductsOfShapeRel", [cls (K0 + 3), cls (K0 + 5)]),  -- C0 + 110
  (SQ ⟶ .prop, w!"\\operatorname{CoproductsOfShapeDisjoint}", w!"Leanify.Types.CoproductsOfShapeDisjointRel", [cls (K0 + 3)]),  -- C0 + 111
  (.prop, w!"\\operatorname{HasIterationOfShape}", w!"Leanify.Types.HasIterationOfShapeRel", [cls (K0 + 3), cls 34 Q]),  -- C0 + 112
  (PQ ⟶ P ⟶ .prop, w!"\\operatorname{MeromorphicNFAt}", w!"Leanify.Types.MeromorphicNFAtOf", [cls 145, cls 26 Q, clsOver 40 P Q]),  -- C0 + 113
  (PQ ⟶ SP ⟶ .prop, w!"\\operatorname{MeromorphicNFOn}", w!"Leanify.Types.MeromorphicNFOnOf", [cls 145, cls 26 Q, clsOver 40 P Q]),  -- C0 + 114
  (PQ ⟶ P ⟶ Q, w!"\\operatorname{meromorphicTrailingCoeffAt}", w!"Leanify.Types.trailingCoeffAtOf", [cls 145, cls 26 Q, clsOver 40 P Q]),  -- C0 + 115
  (PQ ⟶ P ⟶ P ⟶ Q, w!"\\operatorname{dslope}", w!"Leanify.Types.dslopeOf", [cls 145, cls 26 Q, clsOver 40 P Q]),  -- C0 + 116
  (PQ ⟶ P ⟶ .real, w!"\\operatorname{analyticOrderNatAt}", w!"Leanify.Types.analyticOrderNatAtOf", [cls 145, cls 26 Q, clsOver 40 P Q]),  -- C0 + 117
  (P ⟶ PQ ⟶ P ⟶ Q, w!"\\operatorname{toMeromorphicNFAt}", w!"Leanify.Types.toMeromorphicNFAtOf", [cls 145, cls 26 Q, clsOver 40 P Q]),  -- C0 + 118
  (P ⟶ PQ ⟶ SP ⟶ Q, w!"\\operatorname{toMeromorphicNFOn}", w!"Leanify.Types.toMeromorphicNFOnOf", [cls 145, cls 26 Q, clsOver 40 P Q]),  -- C0 + 119
  (PQ ⟶ P ⟶ .prop, w!"\\operatorname{CPolynomialAt}", w!"Leanify.Types.CPolyAtOf", [cls 145 (.par 2), cls 26, clsOver 40 (.par 2), cls 26 Q, clsOver 40 (.par 2) Q]),  -- C0 + 120
  (PQ ⟶ SP ⟶ .prop, w!"\\operatorname{CPolynomialOn}", w!"Leanify.Types.CPolyOnOf", [cls 145 (.par 2), cls 26, clsOver 40 (.par 2), cls 26 Q, clsOver 40 (.par 2) Q]),  -- C0 + 121
  (PQ ⟶ P ⟶ .prop, w!"\\operatorname{IsSymmSndFDerivAt}", w!"Leanify.Types.SymmSndAtOf", [cls 145 (.par 2), cls 26, clsOver 40 (.par 2), cls 26 Q, clsOver 40 (.par 2) Q]),  -- C0 + 122
  (PQ ⟶ SP ⟶ P ⟶ .prop, w!"\\operatorname{IsSymmSndFDerivWithinAt}", w!"Leanify.Types.SymmSndWithinAtOf", [cls 145 (.par 2), cls 26, clsOver 40 (.par 2), cls 26 Q, clsOver 40 (.par 2) Q]),  -- C0 + 123
  (PQ ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{LineDifferentiableAt}", w!"Leanify.Types.LineDiffAtOf", [cls 145 (.par 2), cls 26, clsOver 40 (.par 2), cls 26 Q, clsOver 40 (.par 2) Q]),  -- C0 + 124
  (PQ ⟶ SP ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{LineDifferentiableWithinAt}", w!"Leanify.Types.LineDiffWithinAtOf", [cls 145 (.par 2), cls 26, clsOver 40 (.par 2), cls 26 Q, clsOver 40 (.par 2) Q]),  -- C0 + 125
  (PQ ⟶ Q ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{HasLineDerivAt}", w!"Leanify.Types.HasLineDerivAtOf", [cls 145 (.par 2), cls 26, clsOver 40 (.par 2), cls 26 Q, clsOver 40 (.par 2) Q]),  -- C0 + 126
  (PQ ⟶ Q ⟶ SP ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{HasLineDerivWithinAt}", w!"Leanify.Types.HasLineDerivWithinAtOf", [cls 145 (.par 2), cls 26, clsOver 40 (.par 2), cls 26 Q, clsOver 40 (.par 2) Q]),  -- C0 + 127
  (PQ ⟶ SP ⟶ P ⟶ P ⟶ Q, w!"\\operatorname{lineDerivWithin}", w!"Leanify.Types.lineDerivWithinOf", [cls 145 (.par 2), cls 26, clsOver 40 (.par 2), cls 26 Q, clsOver 40 (.par 2) Q]),  -- C0 + 128
  (PQ ⟶ .prop, w!"\\operatorname{AlgebraicIndependent}", w!"Leanify.Types.AlgIndepFam", [cls 11 (.par 2), cls 11 Q, clsOver 37 (.par 2) Q]),  -- C0 + 129
  (PQ ⟶ .prop, w!"\\operatorname{IsTranscendenceBasis}", w!"Leanify.Types.TranscBasisFam", [cls 11 (.par 2), cls 11 Q, clsOver 37 (.par 2) Q]),  -- C0 + 130
  (PQ ⟶ .prop, w!"\\operatorname{OrthogonalIdempotents}", w!"Leanify.Types.OrthIdemFam", [cls 10 Q]),  -- C0 + 131
  (PQ ⟶ .prop, w!"\\operatorname{CompleteOrthogonalIdempotents}", w!"Leanify.Types.ComplOrthIdemFam", [cls 10 Q, cls 21]),  -- C0 + 132
  (PQ ⟶ .prop, w!"\\operatorname{ConvexIndependent}", w!"Leanify.Types.ConvexIndepFam", [cls 26 Q, clsR 27 Q]),  -- C0 + 133
  (PQ ⟶ SP ⟶ P ⟶ .prop, w!"\\operatorname{MinimalFor}", w!"Leanify.Types.MinimalForOf", [cls 30 Q]),  -- C0 + 134
  (PQ ⟶ SP ⟶ P ⟶ .prop, w!"\\operatorname{MaximalFor}", w!"Leanify.Types.MaximalForOf", [cls 30 Q]),  -- C0 + 135
  ((SP ⟶ .prop) ⟶ .prop, w!"\\operatorname{IsPartition}", w!"Leanify.Types.IsPartitionOf", []),  -- C0 + 136
  ((SP ⟶ .prop) ⟶ .prop, w!"\\operatorname{IsSetAlgebra}", w!"Leanify.Types.IsSetAlgebraOf", []),  -- C0 + 137
  ((SP ⟶ .prop) ⟶ .prop, w!"\\operatorname{IsCompactSystem}", w!"Leanify.Types.IsCompactSystemOf", []),  -- C0 + 138
  ((SP ⟶ .prop) ⟶ .prop, w!"\\operatorname{IsCountablySpanning}", w!"Leanify.Types.IsCountablySpanningOf", []),  -- C0 + 139
  ((SP ⟶ .prop) ⟶ .prop, w!"\\operatorname{FiniteInter}", w!"Leanify.Types.FiniteInterOf", []),  -- C0 + 140
  ((SP ⟶ .prop) ⟶ .prop, w!"\\operatorname{IsOfFiniteCharacter}", w!"Leanify.Types.IsOfFiniteCharacterOf", []),  -- C0 + 141
  ((SP ⟶ .prop) ⟶ .prop, w!"\\operatorname{IsCoherentWith}", w!"Leanify.Types.IsCoherentWithOf", [cls 13]),  -- C0 + 142
  ((SP ⟶ .prop) ⟶ SP ⟶ .prop, w!"\\operatorname{GenerateMeasurable}", w!"Leanify.Types.GenerateMeasurableOf", []),  -- C0 + 143
  ((SP ⟶ .prop) ⟶ SP ⟶ .prop, w!"\\operatorname{GenerateOpen}", w!"Leanify.Types.GenerateOpenOf", []),  -- C0 + 144
  ((SP ⟶ .prop) ⟶ SP ⟶ .prop, w!"\\operatorname{GenerateHas}", w!"Leanify.Types.GenerateHasOf", []),  -- C0 + 145
  ((SP ⟶ .prop) ⟶ SP ⟶ .prop, w!"\\operatorname{GenerateSets}", w!"Leanify.Types.GenerateSetsOf", []),  -- C0 + 146
  ((SP ⟶ .prop) ⟶ SP ⟶ .prop, w!"\\operatorname{CountableGenerateSets}", w!"Leanify.Types.CountableGenerateSetsOf", []),  -- C0 + 147
  ((SP ⟶ .prop) ⟶ SP ⟶ .prop, w!"\\operatorname{DirSupClosedOn}", w!"Leanify.Types.DirSupClosedOnOf", [cls 32]),  -- C0 + 148
  ((SP ⟶ .prop) ⟶ SP ⟶ .prop, w!"\\operatorname{DirSupInaccOn}", w!"Leanify.Types.DirSupInaccOnOf", [cls 32]),  -- C0 + 149
  (SP ⟶ (SP ⟶ .prop), w!"\\operatorname{irreducibleComponents}", w!"Leanify.Types.irreducibleComponentsOf", [cls 13]),  -- C0 + 150
  (SP ⟶ (SP ⟶ .prop), w!"\\operatorname{constructibleTopologySubbasis}", w!"Leanify.Types.constructibleSubbasisOf", [cls 13])]  -- C0 + 151
-- (the table in two parts: one list of this length is more than the compiler takes)
def table2 : List (Ty × Codes × Codes × List Ty) := [
  (PQ ⟶ SP ⟶ Q, w!"\\operatorname{inf}", w!"Leanify.Types.finInfOf", [cls 150 Q, cls 194 Q]),  -- C0 + 152
  (PQ ⟶ SP ⟶ Q, w!"\\operatorname{sup}", w!"Leanify.Types.finSupOf", [cls 149 Q, cls 20 Q]),  -- C0 + 153
  (PQ ⟶ SP ⟶ Q, w!"\\operatorname{inf}", w!"Leanify.Types.finInf1Of", [cls 150 Q, cls 20 Q]),  -- C0 + 154
  (PQ ⟶ SP ⟶ Q, w!"\\operatorname{gcd}", w!"Leanify.Types.finGcdOf", [cls 11 Q, cls 459 Q]),  -- C0 + 155
  (PQ ⟶ SP ⟶ Q, w!"\\operatorname{lcm}", w!"Leanify.Types.finLcmOf", [cls 11 Q, cls 459 Q]),  -- C0 + 156
  (PQ ⟶ SP ⟶ .prop, w!"\\operatorname{SupIndep}", w!"Leanify.Types.finSupIndepOf", [cls 81 Q, cls 193 Q]),  -- C0 + 157
  (SP ⟶ SP ⟶ .real, w!"\\operatorname{mulEnergy}", w!"Leanify.Types.mulEnergyOf", [cls 0]),  -- C0 + 158
  (SP ⟶ SP ⟶ .real, w!"\\operatorname{addEnergy}", w!"Leanify.Types.addEnergyOf", [cls 6]),  -- C0 + 159
  (P ⟶ SP ⟶ SP ⟶ .real, w!"\\operatorname{convolution}", w!"Leanify.Types.convolutionOf", [cls 4]),  -- C0 + 160
  (P ⟶ SP ⟶ SP ⟶ .real, w!"\\operatorname{addConvolution}", w!"Leanify.Types.addConvolutionOf", [cls 168]),  -- C0 + 161
  (SP ⟶ P, w!"\\operatorname{finMax}", w!"Leanify.Types.finMaxOf", [cls 34, cls 20]),  -- C0 + 162
  (SP ⟶ P, w!"\\operatorname{finMin}", w!"Leanify.Types.finMinOf", [cls 34, cls 20]),  -- C0 + 163
  (SP ⟶ RP ⟶ .prop, w!"\\operatorname{Pairwise}", w!"Leanify.Types.SetPairwiseOf", []),  -- C0 + 164
  (SP ⟶ RP ⟶ .prop, w!"\\operatorname{Bounded}", w!"Leanify.Types.SetBoundedOf", []),  -- C0 + 165
  (SP ⟶ RP ⟶ .prop, w!"\\operatorname{Unbounded}", w!"Leanify.Types.SetUnboundedOf", []),  -- C0 + 166
  (SP ⟶ RP ⟶ .prop, w!"\\operatorname{WellFoundedOn}", w!"Leanify.Types.SetWellFoundedOnOf", []),  -- C0 + 167
  (SP ⟶ RP ⟶ .prop, w!"\\operatorname{PartiallyWellOrderedOn}", w!"Leanify.Types.SetPWOOnOf", []),  -- C0 + 168
  (P ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{SemiconjBy}", w!"Leanify.Types.SemiconjByOf", [cls 0]),  -- C0 + 169
  (P ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{AddSemiconjBy}", w!"Leanify.Types.AddSemiconjByOf", [cls 6]),  -- C0 + 170
  ((P ⟶ P) ⟶ (P ⟶ P) ⟶ .prop, w!"\\operatorname{Commute}", w!"Leanify.Types.FunCommuteOf", []),  -- C0 + 171
  (PQ ⟶ (P ⟶ P) ⟶ (Q ⟶ Q) ⟶ .prop, w!"\\operatorname{Semiconj}", w!"Leanify.Types.FunSemiconjOf", []),  -- C0 + 172
  ((P ⟶ SQ) ⟶ .prop, w!"\\operatorname{UpperHemicontinuous}", w!"Leanify.Types.UpperHemiOf", [cls 13, cls 13 Q]),  -- C0 + 173
  ((P ⟶ SQ) ⟶ P ⟶ .prop, w!"\\operatorname{UpperHemicontinuousAt}", w!"Leanify.Types.UpperHemiAtOf", [cls 13, cls 13 Q]),  -- C0 + 174
  ((P ⟶ SQ) ⟶ SP ⟶ .prop, w!"\\operatorname{UpperHemicontinuousOn}", w!"Leanify.Types.UpperHemiOnOf", [cls 13, cls 13 Q]),  -- C0 + 175
  ((P ⟶ SQ) ⟶ SP ⟶ P ⟶ .prop, w!"\\operatorname{UpperHemicontinuousWithinAt}", w!"Leanify.Types.UpperHemiWithinAtOf", [cls 13, cls 13 Q]),  -- C0 + 176
  ((P ⟶ SQ) ⟶ .prop, w!"\\operatorname{LowerHemicontinuous}", w!"Leanify.Types.LowerHemiOf", [cls 13, cls 13 Q]),  -- C0 + 177
  ((P ⟶ SQ) ⟶ P ⟶ .prop, w!"\\operatorname{LowerHemicontinuousAt}", w!"Leanify.Types.LowerHemiAtOf", [cls 13, cls 13 Q]),  -- C0 + 178
  ((P ⟶ SQ) ⟶ SP ⟶ .prop, w!"\\operatorname{LowerHemicontinuousOn}", w!"Leanify.Types.LowerHemiOnOf", [cls 13, cls 13 Q]),  -- C0 + 179
  ((P ⟶ SQ) ⟶ SP ⟶ P ⟶ .prop, w!"\\operatorname{LowerHemicontinuousWithinAt}", w!"Leanify.Types.LowerHemiWithinAtOf", [cls 13, cls 13 Q]),  -- C0 + 180
  (P ⟶ P, w!"\\lvert #1\\rvert_m", w!"Leanify.Types.mabsOf", [cls 81, cls 4]),  -- C0 + 181
  ((P ⟶ P) ⟶ P ⟶ P, w!"\\operatorname{logDeriv}", w!"Leanify.Types.logDerivMapOf", [cls 145]),  -- C0 + 182
  (PQ ⟶ (P ⟶ .par 2) ⟶ .prop, w!"\\operatorname{Monovary}", w!"Leanify.Types.MonovaryOf", [cls 32 Q, cls 32 (.par 2)]),  -- C0 + 183
  (PQ ⟶ (P ⟶ .par 2) ⟶ .prop, w!"\\operatorname{Antivary}", w!"Leanify.Types.AntivaryOf", [cls 32 Q, cls 32 (.par 2)]),  -- C0 + 184
  (PQ ⟶ (P ⟶ .par 2) ⟶ SP ⟶ .prop, w!"\\operatorname{MonovaryOn}", w!"Leanify.Types.MonovaryOnOf", [cls 32 Q, cls 32 (.par 2)]),  -- C0 + 185
  (PQ ⟶ (P ⟶ .par 2) ⟶ SP ⟶ .prop, w!"\\operatorname{AntivaryOn}", w!"Leanify.Types.AntivaryOnOf", [cls 32 Q, cls 32 (.par 2)]),  -- C0 + 186
  (PQ ⟶ (P ⟶ .par 2) ⟶ .prop, w!"\\operatorname{FactorsThrough}", w!"Leanify.Types.FactorsThroughOf", []),  -- C0 + 187
  (PQ ⟶ P ⟶ P ⟶ Q, w!"\\operatorname{lineDeriv}", w!"Leanify.Types.lineDerivAtOf", [cls 145 (.par 2), cls 26, clsOver 40 (.par 2), cls 26 Q, clsOver 40 (.par 2) Q]),  -- C0 + 188
  (GR ⟶ .real ⟶ SP ⟶ .prop, w!"\\operatorname{IsNClique}", w!"Leanify.Types.IsNCliqueOf", []),  -- C0 + 189
  (GR ⟶ .real ⟶ SP ⟶ .prop, w!"\\operatorname{IsNIndepSet}", w!"Leanify.Types.IsNIndepSetOf", []),  -- C0 + 190
  (SP ⟶ SP ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{UniqueMul}", w!"Leanify.Types.UniqueMulOf", [cls 0]),  -- C0 + 191
  (SP ⟶ SP ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{UniqueAdd}", w!"Leanify.Types.UniqueAddOf", [cls 6]),  -- C0 + 192
  (POL ⟶ (.real ⟶ .prop), w!"\\operatorname{supp}", w!"Leanify.Types.polySupportOf", [cls 10]),  -- C0 + 193
  ((P ⟶ P) ⟶ PQ ⟶ .real ⟶ P ⟶ Q, w!"\\operatorname{birkhoffSum}", w!"Leanify.Types.birkhoffSumOf", [cls 169 Q]),  -- C0 + 194
  (P ⟶ Q, w!"\\operatorname{grade}", w!"Leanify.Types.gradeOf", [cls 32, cls 32 Q, clsOver (K0 + 142) Q]),  -- C0 + 195
  ((P ⟶ .real) ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{HasGradientAt}", w!"Leanify.Types.HasGradientAtOf", [cls 26, clsR 28, cls 29]),  -- C0 + 196
  ((P ⟶ .real) ⟶ P ⟶ SP ⟶ P ⟶ .prop, w!"\\operatorname{HasGradientWithinAt}", w!"Leanify.Types.HasGradientWithinAtOf", [cls 26, clsR 28, cls 29]),  -- C0 + 197
  ((P ⟶ .real) ⟶ P ⟶ P, w!"\\nabla", w!"Leanify.Types.gradientOf", [cls 26, clsR 28, cls 29]),  -- C0 + 198
  ((P ⟶ .real) ⟶ SP ⟶ P ⟶ P, w!"\\nabla", w!"Leanify.Types.gradientWithinOf", [cls 26, clsR 28, cls 29])]  -- C0 + 199
def table : List (Ty × Codes × Codes × List Ty) := table1 ++ table2
/-- The guards of the indexed sorts (the first index, `guards`, and the second, `guards2`: the
source and the target of a morphism), and the constants over them. -/
def guards : List Nat := [C0 + 40]
def guards2 : List Nat := [C0 + 46]
def indexed : List Nat := [C0 + 41, C0 + 43, C0 + 44, C0 + 45]
-- «SegA4: nouns of types»
def kinds : List Noun := [
  kindOver phrase!"graded order" phrase!"graded orders" [cls 32, clsOver (K0 + 142) Q] "over a preordered set `O` of the article: a preordered set with a strictly monotone grade into `O` that takes covering elements to covering elements (Mathlib `GradeOrder`)",
  kindOver phrase!"min-graded order" phrase!"min-graded orders" [cls 32, clsOver (K0 + 143) Q] "over a preordered set `O` of the article: a graded order whose minimal elements have minimal grades (Mathlib `GradeMinOrder`)",
  kindOver phrase!"max-graded order" phrase!"max-graded orders" [cls 32, clsOver (K0 + 144) Q] "over a preordered set `O` of the article: a graded order whose maximal elements have maximal grades (Mathlib `GradeMaxOrder`)",
  kindOver phrase!"bounded-graded order" phrase!"bounded-graded orders" [cls 32, clsOver (K0 + 145) Q] "over a preordered set `O` of the article: a graded order whose minimal and maximal elements have minimal and maximal grades (Mathlib `GradeBoundedOrder`)",
  kindOver phrase!"linear category" phrase!"linear categories" [cls (K0 + 3), cls (K0 + 6), clsOver (K0 + 146) Q] "over a semiring `R` of the article: a preadditive category whose morphisms between two objects are a module over `R`, with bilinear composition (Mathlib `CategoryTheory.Linear`)",
  kindOver phrase!"shifted category" phrase!"shifted categories" [cls (K0 + 3), clsOver (K0 + 147) Q] "over an additive monoid `A` of the article: a category with a shift functor for every element of `A`, additive in the element up to isomorphism (Mathlib `CategoryTheory.HasShift`)",
  kindOver phrase!"enriched category" phrase!"enriched categories" [clsOver (K0 + 148) Q] "over a monoidal category `V` of the article: objects with an object of morphisms in `V` between every two, with identities and composition in `V` (Mathlib `CategoryTheory.EnrichedCategory`)",
  kindOver phrase!"measurable-space action set" phrase!"measurable-space action sets" [cls 85, clsOver 178 Q] "over a group `G` of the article: a set with an action of `G` and a sigma-algebra (Mathlib `MulAction G X`, `MeasurableSpace X`)",
  kindOver phrase!"measurable-space additive action set" phrase!"measurable-space additive action sets" [cls 85, clsOver (SegB1.K0 + 54) Q] "over an additive monoid `G` of the article: a set with an additive action of `G` and a sigma-algebra (Mathlib `AddAction G X`, `MeasurableSpace X`)",
  kind phrase!"group with a lattice order" phrase!"groups with a lattice order" [4, 81] "a group with an order that is a lattice (Mathlib `Group`, `Lattice`)",
  kind phrase!"groupoid" phrase!"groupoids" [K0 + 124] "a small category with an inverse of every morphism (Mathlib `CategoryTheory.Groupoid`)",
  kind phrase!"category" phrase!"categories" [K0 + 3] "a small category: its objects are the elements, its morphisms the sort `morphism from $X$ to $Y$` (Mathlib `CategoryTheory.Category`)",
  kind phrase!"topological star ring" phrase!"topological star rings" [10, 93, 13] "a star ring with a topology (Mathlib `Ring`, `StarRing`, `TopologicalSpace`)",
  kind phrase!"measure space" phrase!"measure spaces" [K0 + 0] "a measurable space with a chosen measure, its volume (Mathlib `MeasureTheory.MeasureSpace`)",
  kindOver phrase!"normed space" phrase!"normed spaces" [cls 26, clsOver 40 Q] "over a normed field `K` of the article: `a normed space $E$ over $K$` (Mathlib `NormedAddCommGroup E`, `NormedSpace K E`)",
  kind phrase!"normalized GCD domain" phrase!"normalized GCD domains" [11, 459] "a commutative ring with normal greatest common divisors, which is then an integral domain (Mathlib `CommRing`, `NormalizedGCDMonoid`)",
  kind phrase!"normalized unique factorization domain" phrase!"normalized unique factorization domains" [11, 48, 53, 458] "a unique factorization domain with a choice of a normal associate of each element (Mathlib `CommRing`, `IsDomain`, `UniqueFactorizationMonoid`, `NormalizationMonoid`)"]
-- «SegA4: modifiers of nouns of types»
-- (relations of three types: a module over the ring of the scalars and over an algebra over it)
def kindMods : List Modifier := [
  kindAdj phrase!"decomposition" (K0 + 141) "of a monoid: an element that divides a product is a product of divisors of the factors (Mathlib `DecompositionMonoid`)",
  { phrase := phrase!"with continuous additive translations", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (Tm.mkAnd (.inst (cls 13)) (.inst (clsOver (K0 + 138) Q))),
    doc := "of a set with an additive action of a monoid: a topology in which every `x ↦ g +ᵥ x` is continuous (Mathlib `ContinuousConstVAdd`)" },
  { phrase := phrase!"with measurable additive translations", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (Tm.mkAnd (.inst (cls 85)) (.inst (clsOver (K0 + 139) Q))),
    doc := "of a set with an additive action of a monoid: a sigma-algebra in which every `x ↦ g +ᵥ x` is measurable (Mathlib `MeasurableConstVAdd`)" },
  { phrase := phrase!"with measurable translations", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (Tm.mkAnd (.inst (cls 85)) (.inst (clsOver (K0 + 140) Q))),
    doc := "of a set with an action of a group: a sigma-algebra in which every `x ↦ g • x` is measurable (Mathlib `MeasurableConstSMul`)" },
  { phrase := phrase!"semicartesian", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 125))),
    doc := "of a category: monoidal, with a terminal object as unit (Mathlib `CategoryTheory.SemiCartesianMonoidalCategory`)" },
  { phrase := phrase!"right rigid", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 126))),
    doc := "of a monoidal category: every object has a right dual (Mathlib `CategoryTheory.RightRigidCategory`)" },
  { phrase := phrase!"left rigid", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 127))),
    doc := "of a monoidal category: every object has a left dual (Mathlib `CategoryTheory.LeftRigidCategory`)" },
  { phrase := phrase!"rigid", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 128))),
    doc := "of a monoidal category: every object has a right and a left dual (Mathlib `CategoryTheory.RigidCategory`)" },
  { phrase := phrase!"copy-discard", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 129))),
    doc := "of a monoidal category: symmetric, with a commutative comonoid structure on every object (Mathlib `CategoryTheory.CopyDiscardCategory`)" },
  { phrase := phrase!"markov", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 130))),
    doc := "of a monoidal category: a copy-discard category in which discarding is natural (Mathlib `CategoryTheory.MarkovCategory`)" },
  { phrase := phrase!"positive markov", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 131))),
    doc := "of a monoidal category: a Markov category in which a deterministic composite splits (Mathlib `CategoryTheory.PositiveCategory`)" },
  { phrase := phrase!"with fibrations", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 132))),
    doc := "of a category: a class of morphisms called fibrations (Mathlib `HomotopicalAlgebra.CategoryWithFibrations`)" },
  { phrase := phrase!"with cofibrations", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 133))),
    doc := "of a category: a class of morphisms called cofibrations (Mathlib `HomotopicalAlgebra.CategoryWithCofibrations`)" },
  { phrase := phrase!"with weak equivalences", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 134))),
    doc := "of a category: a class of morphisms called weak equivalences (Mathlib `HomotopicalAlgebra.CategoryWithWeakEquivalences`)" },
  { phrase := phrase!"model", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 135))),
    doc := "of a category: with fibrations, cofibrations and weak equivalences that satisfy the axioms of a model category (Mathlib `HomotopicalAlgebra.ModelCategory`)" },
  { phrase := phrase!"with finitely many objects and morphisms", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 136))),
    doc := "of a category: its objects are finitely many, and so are the morphisms between two of them (Mathlib `CategoryTheory.FinCategory`)" },
  { phrase := phrase!"nonpreadditive abelian", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 137))),
    doc := "of a category: with zero object, zero morphisms, kernels, cokernels, finite products and coproducts, and every monomorphism and epimorphism normal (Mathlib `CategoryTheory.NonPreadditiveAbelian`)" },
  kindRel phrase!"with limits of shape $v$" (C0 + 105) "of a category and a category of indices: every diagram of that shape has a limit (Mathlib `CategoryTheory.Limits.HasLimitsOfShape`)",
  kindRel phrase!"with colimits of shape $v$" (C0 + 106) "of a category and a category of indices: every diagram of that shape has a colimit (Mathlib `CategoryTheory.Limits.HasColimitsOfShape`)",
  kindRel phrase!"with weak limits of shape $v$" (C0 + 107) "of a category and a category of indices: every diagram of that shape has a weak limit (Mathlib `CategoryTheory.Limits.HasWeakLimitsOfShape`)",
  { phrase := phrase!"with products of shape $v$", prenominal := false, ty := .kind 0,
    pred := .lam (.kind 1) .tt (.lam (.kind 0) .tt (.app (.constAt (C0 + 108) [P, Q]) (.lam Q .tt .tt))),
    doc := "of a category and a set of indices: every family indexed by it has a product (Mathlib `CategoryTheory.Limits.HasProductsOfShape`)" },
  { phrase := phrase!"with coproducts of shape $v$", prenominal := false, ty := .kind 0,
    pred := .lam (.kind 1) .tt (.lam (.kind 0) .tt (.app (.constAt (C0 + 109) [P, Q]) (.lam Q .tt .tt))),
    doc := "of a category and a set of indices: every family indexed by it has a coproduct (Mathlib `CategoryTheory.Limits.HasCoproductsOfShape`)" },
  { phrase := phrase!"with biproducts of shape $v$", prenominal := false, ty := .kind 0,
    pred := .lam (.kind 1) .tt (.lam (.kind 0) .tt (.app (.constAt (C0 + 110) [P, Q]) (.lam Q .tt .tt))),
    doc := "of a category with zero morphisms and a set of indices: every family indexed by it has a biproduct (Mathlib `CategoryTheory.Limits.HasBiproductsOfShape`)" },
  { phrase := phrase!"with disjoint coproducts of shape $v$", prenominal := false, ty := .kind 0,
    pred := .lam (.kind 1) .tt (.lam (.kind 0) .tt (.app (.constAt (C0 + 111) [P, Q]) (.lam Q .tt .tt))),
    doc := "of a category and a set of indices: every family indexed by it has a disjoint coproduct (Mathlib `CategoryTheory.Limits.CoproductsOfShapeDisjoint`)" },
  kindRel phrase!"with iterations of shape $v$" (C0 + 112) "of a category and a linearly ordered set: it has the colimits needed to iterate a construction along the order (Mathlib `CategoryTheory.Limits.HasIterationOfShape`)",
  { phrase := phrase!"cartesian", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 43))),
    doc := "of a category: monoidal, with the product as tensor product and a terminal object as unit (Mathlib `CategoryTheory.CartesianMonoidalCategory`)" },
  { phrase := phrase!"locally small", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 44))),
    doc := "of a category: the morphisms between two objects are a small set, up to a bijection (Mathlib `CategoryTheory.LocallySmall`)" },
  { phrase := phrase!"with coproducts", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 45))),
    doc := "of a category: every small family of objects has a coproduct (Mathlib `CategoryTheory.Limits.HasCoproducts`)" },
  { phrase := phrase!"with products", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 46))),
    doc := "of a category: every small family of objects has a product (Mathlib `CategoryTheory.Limits.HasProducts`)" },
  { phrase := phrase!"galois", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 47))),
    doc := "of a category: a pre-Galois category with a fibre functor to finite sets (Mathlib `CategoryTheory.GaloisCategory`)" },
  { phrase := phrase!"with countable products", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 48))),
    doc := "of a category: every countable family of objects has a product (Mathlib `CategoryTheory.Limits.HasCountableProducts`)" },
  { phrase := phrase!"with countable coproducts", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 49))),
    doc := "of a category: every countable family of objects has a coproduct (Mathlib `CategoryTheory.Limits.HasCountableCoproducts`)" },
  { phrase := phrase!"with filtered colimits", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 50))),
    doc := "of a category: every small filtered diagram has a colimit (Mathlib `CategoryTheory.Limits.HasFilteredColimits`)" },
  { phrase := phrase!"with cofiltered limits", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 51))),
    doc := "of a category: every small cofiltered diagram has a limit (Mathlib `CategoryTheory.Limits.HasCofilteredLimits`)" },
  { phrase := phrase!"with homology", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 52))),
    doc := "of a category: every short complex has a homology (Mathlib `CategoryTheory.CategoryWithHomology`)" },
  { phrase := phrase!"connected", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 53))),
    doc := "of a category: nonempty, and every two objects are joined by a zigzag of morphisms (Mathlib `CategoryTheory.IsConnected`)" },
  { phrase := phrase!"initially small", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 54))),
    doc := "of a category: a small category has an initial functor to it (Mathlib `CategoryTheory.InitiallySmall`)" },
  { phrase := phrase!"essentially small", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 55))),
    doc := "of a category: equivalent to a small category (Mathlib `CategoryTheory.EssentiallySmall`)" },
  { phrase := phrase!"with a separator and exact filtered colimits", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 56))),
    doc := "of a category: of an abelian category: a Grothendieck abelian category (Mathlib `CategoryTheory.IsGrothendieckAbelian`)" },
  { phrase := phrase!"pre-galois", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 57))),
    doc := "of a category: with finite limits and colimits, quotients by finite groups, and monomorphisms that split off a summand (Mathlib `CategoryTheory.PreGaloisCategory`)" },
  { phrase := phrase!"with strict initial objects", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 58))),
    doc := "of a category: every morphism to an initial object is an isomorphism (Mathlib `CategoryTheory.Limits.HasStrictInitialObjects`)" },
  { phrase := phrase!"precoherent", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 59))),
    doc := "of a category: finite effective epimorphic families can be pulled back along every morphism, up to refinement (Mathlib `CategoryTheory.Precoherent`)" },
  { phrase := phrase!"finitary pre-extensive", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 60))),
    doc := "of a category: with finite coproducts that are stable under pullback (Mathlib `CategoryTheory.FinitaryPreExtensive`)" },
  { phrase := phrase!"with countably many objects and morphisms", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 61))),
    doc := "of a category: a countable category (Mathlib `CategoryTheory.CountableCategory`)" },
  { phrase := phrase!"with subobject classifier", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 62))),
    doc := "of a category: an object that classifies the subobjects of every object (Mathlib `CategoryTheory.HasSubobjectClassifier`)" },
  { phrase := phrase!"with strong epi-mono factorisations", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 63))),
    doc := "of a category: every morphism is a strong epimorphism followed by a monomorphism (Mathlib `CategoryTheory.Limits.HasStrongEpiMonoFactorisations`)" },
  { phrase := phrase!"finally small", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 64))),
    doc := "of a category: a small category has a final functor to it (Mathlib `CategoryTheory.FinallySmall`)" },
  { phrase := phrase!"with separator", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 65))),
    doc := "of a category: some object is a separator (Mathlib `CategoryTheory.HasSeparator`)" },
  { phrase := phrase!"preconnected", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 66))),
    doc := "of a category: every two objects are joined by a zigzag of morphisms (Mathlib `CategoryTheory.IsPreconnected`)" },
  { phrase := phrase!"with monic coproduct inclusions", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 67))),
    doc := "of a category: the inclusions of a binary coproduct are monomorphisms (Mathlib `CategoryTheory.Limits.MonoCoprod`)" },
  { phrase := phrase!"adhesive", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 68))),
    doc := "of a category: with pullbacks, and pushouts along monomorphisms that are van Kampen (Mathlib `CategoryTheory.Adhesive`)" },
  { phrase := phrase!"with strict terminal objects", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 69))),
    doc := "of a category: every morphism from a terminal object is an isomorphism (Mathlib `CategoryTheory.Limits.HasStrictTerminalObjects`)" },
  { phrase := phrase!"accessible", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 70))),
    doc := "of a category: for a regular cardinal: with filtered colimits of that size and generated under them by a set of presentable objects (Mathlib `CategoryTheory.IsAccessibleCategory`)" },
  { phrase := phrase!"with normal epimorphisms", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 71))),
    doc := "of a category with zero morphisms: every epimorphism is a cokernel (Mathlib `CategoryTheory.IsNormalEpiCategory`)" },
  { phrase := phrase!"with normal monomorphisms", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 72))),
    doc := "of a category with zero morphisms: every monomorphism is a kernel (Mathlib `CategoryTheory.IsNormalMonoCategory`)" },
  { phrase := phrase!"with monic morphisms from the initial object", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 73))),
    doc := "of a category: every morphism from an initial object is a monomorphism (Mathlib `CategoryTheory.Limits.InitialMonoClass`)" },
  { phrase := phrase!"regular", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 74))),
    doc := "of a category: with finite limits and coequalizers of kernel pairs, and regular epimorphisms stable under pullback (Mathlib `CategoryTheory.Regular`)" },
  { phrase := phrase!"discrete", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 75))),
    doc := "of a category: every morphism is an identity (Mathlib `CategoryTheory.IsDiscrete`)" },
  { phrase := phrase!"sifted", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 76))),
    doc := "of a category: nonempty, and the diagonal functor is final (Mathlib `CategoryTheory.IsSifted`)" },
  { phrase := phrase!"with all morphisms invertible", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 77))),
    doc := "of a category: every morphism is an isomorphism (Mathlib `CategoryTheory.IsGroupoid`)" },
  { phrase := phrase!"with coseparator", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 78))),
    doc := "of a category: some object is a coseparator (Mathlib `CategoryTheory.HasCoseparator`)" },
  { phrase := phrase!"with reflexive coequalizers", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 79))),
    doc := "of a category: every reflexive pair has a coequalizer (Mathlib `CategoryTheory.Limits.HasReflexiveCoequalizers`)" },
  { phrase := phrase!"with wide pullbacks", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 80))),
    doc := "of a category: every small family of morphisms to one object has a pullback (Mathlib `CategoryTheory.Limits.HasWidePullbacks`)" },
  { phrase := phrase!"with strong epimorphisms", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 81))),
    doc := "of a category: every epimorphism is strong (Mathlib `CategoryTheory.StrongEpiCategory`)" },
  { phrase := phrase!"with detector", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 82))),
    doc := "of a category: some object is a detector (Mathlib `CategoryTheory.HasDetector`)" },
  { phrase := phrase!"with coreflexive equalizers", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 83))),
    doc := "of a category: every coreflexive pair has an equalizer (Mathlib `CategoryTheory.Limits.HasCoreflexiveEqualizers`)" },
  { phrase := phrase!"skeletal", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 84))),
    doc := "of a category: isomorphic objects are equal (Mathlib `CategoryTheory.Skeletal`)" },
  { phrase := phrase!"with codetector", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 85))),
    doc := "of a category: some object is a codetector (Mathlib `CategoryTheory.HasCodetector`)" },
  { phrase := phrase!"with regular epimorphisms", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 86))),
    doc := "of a category: every epimorphism is regular (Mathlib `CategoryTheory.IsRegularEpiCategory`)" },
  { phrase := phrase!"with finite wide pullbacks", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 87))),
    doc := "of a category: every finite family of morphisms to one object has a pullback (Mathlib `CategoryTheory.Limits.HasFiniteWidePullbacks`)" },
  { phrase := phrase!"with finite wide pushouts", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 88))),
    doc := "of a category: every finite family of morphisms from one object has a pushout (Mathlib `CategoryTheory.Limits.HasFiniteWidePushouts`)" },
  { phrase := phrase!"with regular monomorphisms", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 89))),
    doc := "of a category: every monomorphism is regular (Mathlib `CategoryTheory.IsRegularMonoCategory`)" },
  { phrase := phrase!"with split epimorphisms", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 90))),
    doc := "of a category: every epimorphism splits (Mathlib `CategoryTheory.SplitEpiCategory`)" },
  { phrase := phrase!"with countable limits", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 91))),
    doc := "of a category: every diagram of a countable shape has a limit (Mathlib `CategoryTheory.Limits.HasCountableLimits`)" },
  { phrase := phrase!"locally presentable", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 92))),
    doc := "of a category: accessible with all small colimits (Mathlib `CategoryTheory.IsLocallyPresentable`)" },
  { phrase := phrase!"finitely accessible", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 93))),
    doc := "of a category: with filtered colimits and generated under them by a set of finitely presentable objects (Mathlib `CategoryTheory.IsFinitelyAccessibleCategory`)" },
  { phrase := phrase!"with countable colimits", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 94))),
    doc := "of a category: every diagram of a countable shape has a colimit (Mathlib `CategoryTheory.Limits.HasCountableColimits`)" },
  { phrase := phrase!"with wide pushouts", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 95))),
    doc := "of a category: every small family of morphisms from one object has a pushout (Mathlib `CategoryTheory.Limits.HasWidePushouts`)" },
  { phrase := phrase!"with split monomorphisms", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 96))),
    doc := "of a category: every monomorphism splits (Mathlib `CategoryTheory.SplitMonoCategory`)" },
  { phrase := phrase!"sifted-or-empty", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 97))),
    doc := "of a category: the diagonal functor is final (Mathlib `CategoryTheory.IsSiftedOrEmpty`)" },
  { phrase := phrase!"with weak kernels", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 98))),
    doc := "of a category with zero morphisms: every morphism has a weak kernel (Mathlib `CategoryTheory.Limits.HasWeakKernels`)" },
  { phrase := phrase!"with strong monomorphisms", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 99))),
    doc := "of a category: every monomorphism is strong (Mathlib `CategoryTheory.StrongMonoCategory`)" },
  { phrase := phrase!"artinian", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 100))),
    doc := "of a category: essentially small, and every object is artinian (Mathlib `CategoryTheory.Artinian`)" },
  { phrase := phrase!"with weak equalizers", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 101))),
    doc := "of a category: every two parallel morphisms have a weak equalizer (Mathlib `CategoryTheory.Limits.HasWeakEqualizers`)" },
  { phrase := phrase!"noetherian", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 102))),
    doc := "of a category: essentially small, and every object is noetherian (Mathlib `CategoryTheory.Noetherian`)" },
  { phrase := phrase!"with wide equalizers", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 103))),
    doc := "of a category: every small family of parallel morphisms has an equalizer (Mathlib `CategoryTheory.Limits.HasWideEqualizers`)" },
  { phrase := phrase!"with disjoint binary coproducts", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 104))),
    doc := "of a category: the inclusions of a binary coproduct are monomorphisms whose pullback is initial (Mathlib `CategoryTheory.Limits.BinaryCoproductsDisjoint`)" },
  { phrase := phrase!"with weak pullbacks", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 105))),
    doc := "of a category: every cospan has a weak pullback (Mathlib `CategoryTheory.Limits.HasWeakPullbacks`)" },
  { phrase := phrase!"with wide coequalizers", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 106))),
    doc := "of a category: every small family of parallel morphisms has a coequalizer (Mathlib `CategoryTheory.Limits.HasWideCoequalizers`)" },
  { phrase := phrase!"locally finitely presentable", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 107))),
    doc := "of a category: finitely accessible with all small colimits (Mathlib `CategoryTheory.IsLocallyFinitelyPresentable`)" },
  { phrase := phrase!"with projective resolutions", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 108))),
    doc := "of a category with zero object and zero morphisms: every object has a projective resolution (Mathlib `CategoryTheory.HasProjectiveResolutions`)" },
  { phrase := phrase!"with injective resolutions", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 109))),
    doc := "of a category with zero object and zero morphisms: every object has an injective resolution (Mathlib `CategoryTheory.HasInjectiveResolutions`)" },
  { phrase := phrase!"well-powered", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 110))),
    doc := "of a locally small category: the subobjects of every object are a small set (Mathlib `CategoryTheory.WellPowered`)" },
  { phrase := phrase!"with tensor product distributing over coproducts on the left", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 111))),
    doc := "of a monoidal category with binary coproducts: `X ⊗ (Y ⨿ Z)` is the coproduct of `X ⊗ Y` and `X ⊗ Z` (Mathlib `CategoryTheory.IsMonoidalLeftDistrib`)" },
  { phrase := phrase!"with tensor product distributing over coproducts on the right", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 112))),
    doc := "of a monoidal category with binary coproducts: `(Y ⨿ Z) ⊗ X` is the coproduct of `Y ⊗ X` and `Z ⊗ X` (Mathlib `CategoryTheory.IsMonoidalRightDistrib`)" },
  { phrase := phrase!"with pullbacks of coproduct inclusions", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 113))),
    doc := "of a category with binary coproducts: every morphism can be pulled back along the inclusions of a coproduct (Mathlib `CategoryTheory.HasPullbacksOfInclusions`)" },
  { phrase := phrase!"with image maps", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 114))),
    doc := "of a category with images: a commutative square induces a morphism of the images (Mathlib `CategoryTheory.Limits.HasImageMaps`)" },
  { phrase := phrase!"with exact countable products", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 115))),
    doc := "of a category with countable products: they are exact (AB4* for countable families) (Mathlib `CategoryTheory.CountableAB4Star`)" },
  { phrase := phrase!"with tensor product distributing over coproducts", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 116))),
    doc := "of a monoidal category with binary coproducts: on the left and on the right (Mathlib `CategoryTheory.IsMonoidalDistrib`)" },
  { phrase := phrase!"with strong epi images", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 117))),
    doc := "of a category with images: the morphism to the image is a strong epimorphism (Mathlib `CategoryTheory.Limits.HasStrongEpiImages`)" },
  { phrase := phrase!"with exact countable coproducts", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 118))),
    doc := "of a category with countable coproducts: they are exact (AB4 for countable families) (Mathlib `CategoryTheory.CountableAB4`)" },
  { phrase := phrase!"with exact filtered colimits", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 119))),
    doc := "of a category with filtered colimits: they are exact (axiom AB5) (Mathlib `CategoryTheory.AB5`)" },
  { phrase := phrase!"with exact coproducts", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 120))),
    doc := "of a category with coproducts: they are exact (axiom AB4) (Mathlib `CategoryTheory.AB4`)" },
  { phrase := phrase!"with exact products", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 121))),
    doc := "of a category with products: they are exact (axiom AB4*) (Mathlib `CategoryTheory.AB4Star`)" },
  { phrase := phrase!"with distributive cartesian product", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 122))),
    doc := "of a cartesian monoidal category with binary coproducts: `X ⊗ (Y ⨿ Z)` is the coproduct of `X ⊗ Y` and `X ⊗ Z` (Mathlib `CategoryTheory.IsCartesianDistributive`)" },
  { phrase := phrase!"with exact cofiltered limits", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 123))),
    doc := "of a category with cofiltered limits: they are exact (axiom AB5*) (Mathlib `CategoryTheory.AB5Star`)" },
  { phrase := phrase!"with binary products", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 26))),
    doc := "of a category: every two objects have a product (Mathlib `CategoryTheory.Limits.HasBinaryProducts`)" },
  { phrase := phrase!"with binary coproducts", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 27))),
    doc := "of a category: every two objects have a coproduct (Mathlib `CategoryTheory.Limits.HasBinaryCoproducts`)" },
  { phrase := phrase!"with limits", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 28))),
    doc := "of a category: every small diagram has a limit (Mathlib `CategoryTheory.Limits.HasLimits`)" },
  { phrase := phrase!"with colimits", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 29))),
    doc := "of a category: every small diagram has a colimit (Mathlib `CategoryTheory.Limits.HasColimits`)" },
  { phrase := phrase!"with images", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 30))),
    doc := "of a category: every morphism has an image (Mathlib `CategoryTheory.Limits.HasImages`)" },
  { phrase := phrase!"balanced", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 31))),
    doc := "of a category: every morphism that is a monomorphism and an epimorphism is an isomorphism (Mathlib `CategoryTheory.Balanced`)" },
  { phrase := phrase!"with enough injectives", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 32))),
    doc := "of a category: every object has a monomorphism to an injective object (Mathlib `CategoryTheory.EnoughInjectives`)" },
  { phrase := phrase!"with enough projectives", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 33))),
    doc := "of a category: every object has an epimorphism from a projective object (Mathlib `CategoryTheory.EnoughProjectives`)" },
  { phrase := phrase!"idempotent complete", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 34))),
    doc := "of a category: every idempotent morphism splits (Mathlib `CategoryTheory.IsIdempotentComplete`)" },
  { phrase := phrase!"braided", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 35))),
    doc := "of a monoidal category: with a braiding `X ⊗ Y ≅ Y ⊗ X` (Mathlib `CategoryTheory.BraidedCategory`)" },
  { phrase := phrase!"symmetric", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 36))),
    doc := "of a monoidal category: braided, and the braiding is its own inverse (Mathlib `CategoryTheory.SymmetricCategory`)" },
  { phrase := phrase!"closed", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 37))),
    doc := "of a monoidal category: tensoring with every object has a right adjoint (Mathlib `CategoryTheory.MonoidalClosed`)" },
  { phrase := phrase!"with additive tensor product", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 38))),
    doc := "of a preadditive monoidal category: the tensor product of morphisms is additive in each variable (Mathlib `CategoryTheory.MonoidalPreadditive`)" },
  { phrase := phrase!"filtered-or-empty", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 39))),
    doc := "of a category: every two objects have a common target and every two parallel morphisms are equalized by a morphism (Mathlib `CategoryTheory.IsFilteredOrEmpty`)" },
  { phrase := phrase!"cofiltered-or-empty", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 40))),
    doc := "of a category: the opposite category is filtered or empty (Mathlib `CategoryTheory.IsCofilteredOrEmpty`)" },
  { phrase := phrase!"finitary extensive", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 41))),
    doc := "of a category: with finite coproducts that are disjoint and stable under pullback (Mathlib `CategoryTheory.FinitaryExtensive`)" },
  { phrase := phrase!"preregular", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 42))),
    doc := "of a category: effective epimorphisms can be pulled back along every morphism, up to a further effective epimorphism (Mathlib `CategoryTheory.Preregular`)" },
  { phrase := phrase!"with zero morphisms", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 5))),
    doc := "of a category: a zero morphism between every two objects, which composition preserves (Mathlib `CategoryTheory.Limits.HasZeroMorphisms`)" },
  { phrase := phrase!"preadditive", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 6))),
    doc := "of a category: the morphisms between two objects are an additive group and composition is biadditive (Mathlib `CategoryTheory.Preadditive`)" },
  { phrase := phrase!"monoidal", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 7))),
    doc := "of a category: with a tensor product of objects and morphisms, a unit object, associators and unitors (Mathlib `CategoryTheory.MonoidalCategory`)" },
  { phrase := phrase!"abelian", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 8))),
    doc := "of a category: preadditive with finite products, kernels and cokernels, in which every monomorphism and epimorphism is normal (Mathlib `CategoryTheory.Abelian`)" },
  { phrase := phrase!"with zero object", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 9))),
    doc := "of a category: an object that is initial and terminal (Mathlib `CategoryTheory.Limits.HasZeroObject`)" },
  { phrase := phrase!"with pullbacks", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 10))),
    doc := "of a category: every cospan has a pullback (Mathlib `CategoryTheory.Limits.HasPullbacks`)" },
  { phrase := phrase!"with pushouts", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 11))),
    doc := "of a category: every span has a pushout (Mathlib `CategoryTheory.Limits.HasPushouts`)" },
  { phrase := phrase!"with initial object", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 12))),
    doc := "of a category: an object with exactly one morphism to every object (Mathlib `CategoryTheory.Limits.HasInitial`)" },
  { phrase := phrase!"with terminal object", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 13))),
    doc := "of a category: an object with exactly one morphism from every object (Mathlib `CategoryTheory.Limits.HasTerminal`)" },
  { phrase := phrase!"with finite products", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 14))),
    doc := "of a category: every finite family of objects has a product (Mathlib `CategoryTheory.Limits.HasFiniteProducts`)" },
  { phrase := phrase!"with finite coproducts", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 15))),
    doc := "of a category: every finite family of objects has a coproduct (Mathlib `CategoryTheory.Limits.HasFiniteCoproducts`)" },
  { phrase := phrase!"with finite limits", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 16))),
    doc := "of a category: every diagram of a finite shape has a limit (Mathlib `CategoryTheory.Limits.HasFiniteLimits`)" },
  { phrase := phrase!"with finite colimits", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 17))),
    doc := "of a category: every diagram of a finite shape has a colimit (Mathlib `CategoryTheory.Limits.HasFiniteColimits`)" },
  { phrase := phrase!"with equalizers", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 18))),
    doc := "of a category: every two parallel morphisms have an equalizer (Mathlib `CategoryTheory.Limits.HasEqualizers`)" },
  { phrase := phrase!"with coequalizers", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 19))),
    doc := "of a category: every two parallel morphisms have a coequalizer (Mathlib `CategoryTheory.Limits.HasCoequalizers`)" },
  { phrase := phrase!"with kernels", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 20))),
    doc := "of a category: every morphism has a kernel (Mathlib `CategoryTheory.Limits.HasKernels`)" },
  { phrase := phrase!"with cokernels", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 21))),
    doc := "of a category: every morphism has a cokernel (Mathlib `CategoryTheory.Limits.HasCokernels`)" },
  { phrase := phrase!"with binary biproducts", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 22))),
    doc := "of a category: every two objects have a biproduct (Mathlib `CategoryTheory.Limits.HasBinaryBiproducts`)" },
  { phrase := phrase!"with finite biproducts", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 23))),
    doc := "of a category: every finite family of objects has a biproduct (Mathlib `CategoryTheory.Limits.HasFiniteBiproducts`)" },
  { phrase := phrase!"filtered", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 24))),
    doc := "of a category: nonempty, every two objects have a common target and every two parallel morphisms are equalized by a morphism (Mathlib `CategoryTheory.IsFiltered`)" },
  { phrase := phrase!"cofiltered", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 25))),
    doc := "of a category: the opposite category is filtered (Mathlib `CategoryTheory.IsCofiltered`)" },
  { phrase := phrase!"with continuous translations", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (Tm.mkAnd (.inst (cls 13)) (.inst (clsOver (K0 + 1) Q))),
    doc := "of a set with an action of a group: a topology in which every `x ↦ g • x` is continuous (Mathlib `ContinuousConstSMul G X`)" },
  { phrase := phrase!"with continuous star", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 2))),
    doc := "of a type with a star and a topology: `x ↦ x⋆` is continuous (Mathlib `ContinuousStar`)" },
  kindRel phrase!"compatible through $v$" (C0 + 19) "of a module over a commutative ring and over an algebra over it: the scalars of the ring act through the algebra, `(r a) m = r (a m)` (Mathlib `IsScalarTower R A M`)" true,
  kindRel phrase!"of commuting scalars over $v$" (C0 + 20) "of a module over a commutative ring and over an algebra over it: the two actions commute, `r (a m) = a (r m)` (Mathlib `SMulCommClass R A M`)" true]
-- «SegA4: nouns»
def nouns : List Noun := [
  { sing := phrase!"partition", plural := phrase!"partitions", ty := SP ⟶ .prop,
    pred := close <| lamT (SP ⟶ .prop) (fun _ => tt) fun a => k1 (C0 + 136) a,
    doc := "of a set of subsets of a type: none is empty and every element lies in exactly one of them (Mathlib `Setoid.IsPartition`)" },
  { sing := phrase!"algebra of sets", plural := phrase!"algebra of setss", ty := SP ⟶ .prop,
    pred := close <| lamT (SP ⟶ .prop) (fun _ => tt) fun a => k1 (C0 + 137) a,
    doc := "of a set of subsets of a type: it contains the empty set and is closed under complements and unions of two (Mathlib `MeasureTheory.IsSetAlgebra`)" },
  { sing := phrase!"compact system", plural := phrase!"compact systems", ty := SP ⟶ .prop,
    pred := close <| lamT (SP ⟶ .prop) (fun _ => tt) fun a => k1 (C0 + 138) a,
    doc := "of a set of subsets of a type: a sequence of its members with empty intersection has finitely many members with empty intersection (Mathlib `IsCompactSystem`)" },
  { sing := phrase!"countably spanning system", plural := phrase!"countably spanning systems", ty := SP ⟶ .prop,
    pred := close <| lamT (SP ⟶ .prop) (fun _ => tt) fun a => k1 (C0 + 139) a,
    doc := "of a set of subsets of a type: countably many of its members cover the type (Mathlib `IsCountablySpanning`)" },
  { sing := phrase!"system closed under finite intersections", plural := phrase!"system closed under finite intersectionss", ty := SP ⟶ .prop,
    pred := close <| lamT (SP ⟶ .prop) (fun _ => tt) fun a => k1 (C0 + 140) a,
    doc := "of a set of subsets of a type: it contains the whole type and the intersection of two of its members (Mathlib `FiniteInter`)" },
  { sing := phrase!"system of finite character", plural := phrase!"system of finite characters", ty := SP ⟶ .prop,
    pred := close <| lamT (SP ⟶ .prop) (fun _ => tt) fun a => k1 (C0 + 141) a,
    doc := "of a set of subsets of a type: a set is in it exactly if all its finite subsets are (Mathlib `Order.IsOfFiniteCharacter`)" },
  { sing := phrase!"coherent system", plural := phrase!"coherent systems", ty := SP ⟶ .prop,
    pred := close <| lamT (SP ⟶ .prop) (fun _ => tt) fun a => k1 (C0 + 142) a,
    doc := "of a set of subsets of a topological space: a set is open exactly if its trace on each of them is open (Mathlib `Topology.IsCoherentWith`)" },
  elemNoun phrase!"fibrant object" phrase!"fibrant objects" (fun x => k1 (C0 + 73) x) "of a category with fibrations and a terminal object: the morphism to the terminal object is a fibration (Mathlib `HomotopicalAlgebra.IsFibrant`)",
  elemNoun phrase!"cofibrant object" phrase!"cofibrant objects" (fun x => k1 (C0 + 74) x) "of a category with cofibrations and an initial object: the morphism from the initial object is a cofibration (Mathlib `HomotopicalAlgebra.IsCofibrant`)",
  elemNoun phrase!"connected object" phrase!"connected objects" (fun x => k1 (C0 + 60) x) "of a category: not initial, and every monomorphism to it from an object that is not initial is an isomorphism (Mathlib `CategoryTheory.PreGaloisCategory.IsConnected`)",
  elemNoun phrase!"subterminal object" phrase!"subterminal objects" (fun x => k1 (C0 + 61) x) "of a category: every object has at most one morphism to it (Mathlib `CategoryTheory.IsSubterminal`)",
  elemNoun phrase!"finitely presentable object" phrase!"finitely presentable objects" (fun x => k1 (C0 + 62) x) "of a category: morphisms from it commute with filtered colimits (Mathlib `CategoryTheory.IsFinitelyPresentable`)",
  elemNoun phrase!"artinian object" phrase!"artinian objects" (fun x => k1 (C0 + 63) x) "of a category: its subobjects satisfy the descending chain condition (Mathlib `CategoryTheory.IsArtinianObject`)",
  elemNoun phrase!"detector" phrase!"detectors" (fun x => k1 (C0 + 64) x) "of a category: a morphism is an isomorphism if every morphism from the object factors uniquely through it (Mathlib `CategoryTheory.IsDetector`)",
  elemNoun phrase!"codetector" phrase!"codetectors" (fun x => k1 (C0 + 65) x) "of a category: a morphism is an isomorphism if every morphism to the object factors uniquely through it (Mathlib `CategoryTheory.IsCodetector`)",
  elemNoun phrase!"noetherian object" phrase!"noetherian objects" (fun x => k1 (C0 + 66) x) "of a category: its subobjects satisfy the ascending chain condition (Mathlib `CategoryTheory.IsNoetherianObject`)",
  elemNoun phrase!"internally projective object" phrase!"internally projective objects" (fun x => k1 (C0 + 67) x) "of a closed monoidal category: the internal hom out of it preserves epimorphisms (Mathlib `CategoryTheory.InternallyProjective`)",
  elemNoun phrase!"presentable object" phrase!"presentable objects" (fun x => k1 (C0 + 68) x) "of a category: presentable for some regular cardinal (Mathlib `CategoryTheory.IsPresentable`)",
  elemNoun phrase!"galois object" phrase!"galois objects" (fun x => k1 (C0 + 69) x) "of a Galois category: connected, and the quotient by its automorphisms is terminal (Mathlib `CategoryTheory.PreGaloisCategory.IsGalois`)",
  elemNoun phrase!"object with injective resolution" phrase!"object with injective resolutions" (fun x => k1 (C0 + 70) x) "of a category with zero object and zero morphisms (Mathlib `CategoryTheory.HasInjectiveResolution`)",
  elemNoun phrase!"object with projective resolution" phrase!"object with projective resolutions" (fun x => k1 (C0 + 71) x) "of a category with zero object and zero morphisms (Mathlib `CategoryTheory.HasProjectiveResolution`)",
  elemNoun phrase!"indecomposable object" phrase!"indecomposable objects" (fun x => k1 (C0 + 72) x) "of a category with zero morphisms and binary biproducts: not zero, and one of the summands of every decomposition is zero (Mathlib `CategoryTheory.Indecomposable`)",
  elemNoun phrase!"zero object" phrase!"zero objects" (fun x => k1 (C0 + 54) x) "of a category: an object with exactly one morphism to and from every object (Mathlib `CategoryTheory.Limits.IsZero`)",
  elemNoun phrase!"projective object" phrase!"projective objects" (fun x => k1 (C0 + 55) x) "of a category: morphisms from it lift along every epimorphism (Mathlib `CategoryTheory.Projective`)",
  elemNoun phrase!"injective object" phrase!"injective objects" (fun x => k1 (C0 + 56) x) "of a category: morphisms to it extend along every monomorphism (Mathlib `CategoryTheory.Injective`)",
  elemNoun phrase!"simple object" phrase!"simple objects" (fun x => k1 (C0 + 57) x) "of a category with zero morphisms: a monomorphism to it is an isomorphism exactly if it is not zero (Mathlib `CategoryTheory.Simple`)",
  elemNoun phrase!"separator" phrase!"separators" (fun x => k1 (C0 + 58) x) "of a category: two morphisms that agree after every morphism from it are equal (Mathlib `CategoryTheory.IsSeparator`)",
  elemNoun phrase!"coseparator" phrase!"coseparators" (fun x => k1 (C0 + 59) x) "of a category: two morphisms that agree before every morphism to it are equal (Mathlib `CategoryTheory.IsCoseparator`)",
  -- (morphisms of a category: `a morphism from $X$ to $Y$`; the two complements are the
  -- guards of the sort, which the Lean statement writes `f : X ⟶ Y`)
  { sing := phrase!"morphism", plural := phrase!"morphisms", ty := cls (K0 + 4), pred := close (lamT (cls (K0 + 4)) (fun _ => tt) fun _ => tt),
    arg := some ([w!"withsource"], P, close <| lamT P (fun _ => tt) fun x => lamT (cls (K0 + 4)) (fun _ => tt) fun f => k2 (C0 + 40) f x),
    arg2 := some ([w!"withtarget"], P, close <| lamT P (fun _ => tt) fun y => lamT (cls (K0 + 4)) (fun _ => tt) fun f => k2 (C0 + 46) f y),
    needsArg := true,
    doc := "of a category, between two of its objects: `Let $f\\colon X\\to Y$ be a morphism` (Mathlib `f : X ⟶ Y`)" },
  -- (said of a morphism: `$f$ is a monomorphism`)
  { sing := phrase!"monomorphism", plural := phrase!"monomorphisms", ty := cls (K0 + 4), pred := close (lamT (cls (K0 + 4)) (fun _ => tt) fun f => k1 (C0 + 43) f),
    doc := "of a morphism of a category (Mathlib `CategoryTheory.Mono`)" },
  { sing := phrase!"epimorphism", plural := phrase!"epimorphisms", ty := cls (K0 + 4), pred := close (lamT (cls (K0 + 4)) (fun _ => tt) fun f => k1 (C0 + 44) f),
    doc := "of a morphism of a category (Mathlib `CategoryTheory.Epi`)" },
  { sing := phrase!"isomorphism", plural := phrase!"isomorphisms", ty := cls (K0 + 4), pred := close (lamT (cls (K0 + 4)) (fun _ => tt) fun f => k1 (C0 + 45) f),
    doc := "of a morphism of a category (Mathlib `CategoryTheory.IsIso`)" },
  { sing := phrase!"topological basis", plural := phrase!"topological bases", ty := SP ⟶ .prop,
    pred := close <| lamT (SP ⟶ .prop) (fun _ => tt) fun a => k1 (C0 + 11) a,
    doc := "a set of open subsets of a topological space such that every open set is a union of members (Mathlib `TopologicalSpace.IsTopologicalBasis`)" },
  { sing := phrase!"pi-system", plural := phrase!"pi-systems", ty := SP ⟶ .prop,
    pred := close <| lamT (SP ⟶ .prop) (fun _ => tt) fun a => k1 (C0 + 12) a,
    doc := "a set of subsets closed under intersections that are not empty (Mathlib `IsPiSystem`)" },
  { sing := phrase!"semiring of sets", plural := phrase!"semirings of sets", ty := SP ⟶ .prop,
    pred := close <| lamT (SP ⟶ .prop) (fun _ => tt) fun a => k1 (C0 + 14) a,
    doc := "a set of subsets that contains the empty set, is closed under intersections, and in which the difference of two members is a finite disjoint union of members (Mathlib `MeasureTheory.IsSetSemiring`)" },
  { sing := phrase!"ring of sets", plural := phrase!"rings of sets", ty := SP ⟶ .prop,
    pred := close <| lamT (SP ⟶ .prop) (fun _ => tt) fun a => k1 (C0 + 15) a,
    doc := "a set of subsets that contains the empty set and is closed under unions and differences (Mathlib `MeasureTheory.IsSetRing`)" }]
-- «SegA4: modifiers»
def mods : List Modifier := [
  { phrase := phrase!"with gradient $v$ at $v$", prenominal := false, ty := P ⟶ .real,
    pred := close <| lamT P (fun _ => tt) fun g => lamT P (fun _ => tt) fun x => lamT (P ⟶ .real) (fun _ => tt) fun f => app (k2 (C0 + 196) f g) x,
    doc := "of a real function on a real Hilbert space, a vector and a point: the function has a derivative at the point, the inner product with the vector (Mathlib `HasGradientAt f g x`)" },
  { phrase := phrase!"with gradient $v$ at $v$ within $v$", prenominal := false, ty := P ⟶ .real,
    pred := close <| lamT P (fun _ => tt) fun g => lamT P (fun _ => tt) fun x => lamT SP (fun _ => tt) fun a => lamT (P ⟶ .real) (fun _ => tt) fun f => app (app (k2 (C0 + 197) f g) a) x,
    doc := "of a real function on a real Hilbert space, a vector, a point and a set: the same along the set (Mathlib `HasGradientWithinAt f g s x`)" },
  { phrase := phrase!"$v$-clique-forming in $v$", prenominal := false, ty := SP,
    pred := close <| lamT .real (fun _ => tt) fun n => lamT GR (fun _ => tt) fun g => lamT SP (fun _ => tt) fun s => app (k2 (C0 + 189) g n) s,
    doc := "of a finite set of vertices, a natural number `n` and a simple graph: the set has `n` vertices and they are pairwise adjacent (Mathlib `SimpleGraph.IsNClique`)" },
  { phrase := phrase!"$v$-independent-set-forming in $v$", prenominal := false, ty := SP,
    pred := close <| lamT .real (fun _ => tt) fun n => lamT GR (fun _ => tt) fun g => lamT SP (fun _ => tt) fun s => app (k2 (C0 + 190) g n) s,
    doc := "of a finite set of vertices, a natural number `n` and a simple graph: the set has `n` vertices and no two of them are adjacent (Mathlib `SimpleGraph.IsNIndepSet`)" },
  { phrase := phrase!"uniquely multiplied with $v$ in $v$ and $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun y => lamT SP (fun _ => tt) fun s => lamT SP (fun _ => tt) fun t => lamT P (fun _ => tt) fun x => app (app (k2 (C0 + 191) s t) x) y,
    doc := "of two elements and two finite subsets: no other pair of an element of the first and one of the second has the same product (sum) (Mathlib `UniqueMul`)" },
  { phrase := phrase!"uniquely added to $v$ in $v$ and $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun y => lamT SP (fun _ => tt) fun s => lamT SP (fun _ => tt) fun t => lamT P (fun _ => tt) fun x => app (app (k2 (C0 + 192) s t) x) y,
    doc := "of two elements and two finite subsets: no other pair of an element of the first and one of the second has the same product (sum) (Mathlib `UniqueAdd`)" },
  { phrase := phrase!"pairwise related by $v$", prenominal := false, ty := SP,
    pred := close <| lamT RP (fun _ => tt) fun r => lamT SP (fun _ => tt) fun a => k2 (C0 + 164) a r,
    doc := "of a subset and a relation on the type: every two different elements of the set are related (Mathlib `Set.Pairwise`)" },
  { phrase := phrase!"relation-bounded by $v$", prenominal := false, ty := SP,
    pred := close <| lamT RP (fun _ => tt) fun r => lamT SP (fun _ => tt) fun a => k2 (C0 + 165) a r,
    doc := "of a subset and a relation on the type: some element is related to by every element of the set (Mathlib `Set.Bounded`)" },
  { phrase := phrase!"relation-unbounded by $v$", prenominal := false, ty := SP,
    pred := close <| lamT RP (fun _ => tt) fun r => lamT SP (fun _ => tt) fun a => k2 (C0 + 166) a r,
    doc := "of a subset and a relation on the type: for every element some element of the set is not related to it (Mathlib `Set.Unbounded`)" },
  { phrase := phrase!"well-founded for $v$", prenominal := false, ty := SP,
    pred := close <| lamT RP (fun _ => tt) fun r => lamT SP (fun _ => tt) fun a => k2 (C0 + 167) a r,
    doc := "of a subset and a relation on the type: the relation is well-founded on the set (Mathlib `Set.WellFoundedOn`)" },
  { phrase := phrase!"partially well-ordered for $v$", prenominal := false, ty := SP,
    pred := close <| lamT RP (fun _ => tt) fun r => lamT SP (fun _ => tt) fun a => k2 (C0 + 168) a r,
    doc := "of a subset and a relation on the type: every sequence in the set has two terms, the earlier related to the later (Mathlib `Set.PartiallyWellOrderedOn`)" },
  { phrase := phrase!"semiconjugating $v$ to $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun x => lamT P (fun _ => tt) fun y => lamT P (fun _ => tt) fun a => app (k2 (C0 + 169) a x) y,
    doc := "of three elements: `a x = y a` (Mathlib `SemiconjBy`)" },
  { phrase := phrase!"additively semiconjugating $v$ to $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun x => lamT P (fun _ => tt) fun y => lamT P (fun _ => tt) fun a => app (k2 (C0 + 170) a x) y,
    doc := "of three elements: `a + x = y + a` (Mathlib `AddSemiconjBy`)" },
  { phrase := phrase!"semiconjugating the map $v$ to the map $v$", prenominal := false, ty := PQ,
    pred := close <| lamT (P ⟶ P) (fun _ => tt) fun ga => lamT (Q ⟶ Q) (fun _ => tt) fun gb => lamT PQ (fun _ => tt) fun f => app (kk2 (C0 + 172) f ga) gb,
    doc := "of a map and a map of each of its two types to itself: `f (g x) = h (f x)` for every `x` (Mathlib `Function.Semiconj`)" },
  { phrase := phrase!"upper hemicontinuous", prenominal := false, ty := P ⟶ SQ,
    pred := close <| lamT (P ⟶ SQ) (fun _ => tt) fun f => app (kk (C0 + 173)) f,
    doc := "of a set-valued map between topological spaces: the points whose value lies in a given open set are a neighbourhood of each of them (Mathlib `UpperHemicontinuous`)" },
  { phrase := phrase!"upper hemicontinuous at $v$", prenominal := false, ty := P ⟶ SQ,
    pred := close <| lamT P (fun _ => tt) fun x => lamT (P ⟶ SQ) (fun _ => tt) fun f => app2 (kk (C0 + 174)) f x,
    doc := "of a set-valued map between topological spaces and a point: the points whose value lies in a given open set are a neighbourhood of each of them (Mathlib `UpperHemicontinuousAt`)" },
  { phrase := phrase!"upper hemicontinuous on $v$", prenominal := false, ty := P ⟶ SQ,
    pred := close <| lamT SP (fun _ => tt) fun a => lamT (P ⟶ SQ) (fun _ => tt) fun f => app2 (kk (C0 + 175)) f a,
    doc := "of a set-valued map between topological spaces and a set: hemicontinuous along the set at each of its points (Mathlib `UpperHemicontinuousOn`)" },
  { phrase := phrase!"upper hemicontinuous at $v$ within $v$", prenominal := false, ty := P ⟶ SQ,
    pred := close <| lamT P (fun _ => tt) fun x => lamT SP (fun _ => tt) fun a => lamT (P ⟶ SQ) (fun _ => tt) fun f => app (app2 (kk (C0 + 176)) f a) x,
    doc := "of a set-valued map between topological spaces, a set and a point: hemicontinuous at the point along the set (Mathlib `UpperHemicontinuousWithinAt`)" },
  { phrase := phrase!"lower hemicontinuous", prenominal := false, ty := P ⟶ SQ,
    pred := close <| lamT (P ⟶ SQ) (fun _ => tt) fun f => app (kk (C0 + 177)) f,
    doc := "of a set-valued map between topological spaces: the points whose value meets a given open set are a neighbourhood of each of them (Mathlib `LowerHemicontinuous`)" },
  { phrase := phrase!"lower hemicontinuous at $v$", prenominal := false, ty := P ⟶ SQ,
    pred := close <| lamT P (fun _ => tt) fun x => lamT (P ⟶ SQ) (fun _ => tt) fun f => app2 (kk (C0 + 178)) f x,
    doc := "of a set-valued map between topological spaces and a point: the points whose value meets a given open set are a neighbourhood of each of them (Mathlib `LowerHemicontinuousAt`)" },
  { phrase := phrase!"lower hemicontinuous on $v$", prenominal := false, ty := P ⟶ SQ,
    pred := close <| lamT SP (fun _ => tt) fun a => lamT (P ⟶ SQ) (fun _ => tt) fun f => app2 (kk (C0 + 179)) f a,
    doc := "of a set-valued map between topological spaces and a set: hemicontinuous along the set at each of its points (Mathlib `LowerHemicontinuousOn`)" },
  { phrase := phrase!"lower hemicontinuous at $v$ within $v$", prenominal := false, ty := P ⟶ SQ,
    pred := close <| lamT P (fun _ => tt) fun x => lamT SP (fun _ => tt) fun a => lamT (P ⟶ SQ) (fun _ => tt) fun f => app (app2 (kk (C0 + 180)) f a) x,
    doc := "of a set-valued map between topological spaces, a set and a point: hemicontinuous at the point along the set (Mathlib `LowerHemicontinuousWithinAt`)" },
  { phrase := phrase!"monovarying along $v$", prenominal := false, ty := PQ,
    pred := close <| lamT (P ⟶ .par 2) (fun _ => tt) fun g => lamT PQ (fun _ => tt) fun f => app2 (lift (.constAt (C0 + 183) [P, Q, .par 2])) f g,
    doc := "of two maps from one type into preordered sets: `g i < g j` gives `f i ≤ f j` (Mathlib `Monovary`)" },
  { phrase := phrase!"antivarying along $v$", prenominal := false, ty := PQ,
    pred := close <| lamT (P ⟶ .par 2) (fun _ => tt) fun g => lamT PQ (fun _ => tt) fun f => app2 (lift (.constAt (C0 + 184) [P, Q, .par 2])) f g,
    doc := "of two maps from one type into preordered sets: `g i < g j` gives `f j ≤ f i` (Mathlib `Antivary`)" },
  { phrase := phrase!"monovarying along $v$ on $v$", prenominal := false, ty := PQ,
    pred := close <| lamT (P ⟶ .par 2) (fun _ => tt) fun g => lamT SP (fun _ => tt) fun a => lamT PQ (fun _ => tt) fun f => app (app2 (lift (.constAt (C0 + 185) [P, Q, .par 2])) f g) a,
    doc := "of two maps from one type into preordered sets and a set of indices: `g i < g j` gives `f i ≤ f j` for indices of the set (Mathlib `MonovaryOn`)" },
  { phrase := phrase!"antivarying along $v$ on $v$", prenominal := false, ty := PQ,
    pred := close <| lamT (P ⟶ .par 2) (fun _ => tt) fun g => lamT SP (fun _ => tt) fun a => lamT PQ (fun _ => tt) fun f => app (app2 (lift (.constAt (C0 + 186) [P, Q, .par 2])) f g) a,
    doc := "of two maps from one type into preordered sets and a set of indices: `g i < g j` gives `f j ≤ f i` for indices of the set (Mathlib `AntivaryOn`)" },
  { phrase := phrase!"sup-independent on the finite set $v$", prenominal := false, ty := PQ,
    pred := close <| lamT SP (fun _ => tt) fun a => lamT PQ (fun _ => tt) fun f => kk2 (C0 + 157) f a,
    doc := "of a map into a lattice with a least element and a finite set of indices: each value is disjoint from the supremum of the values at the other indices of every part of the set (Mathlib `Finset.SupIndep`)" },
  { phrase := phrase!"in the sigma-algebra generated by $v$", prenominal := false, ty := SP,
    pred := close <| lamT (SP ⟶ .prop) (fun _ => tt) fun c => lamT SP (fun _ => tt) fun a => k2 (C0 + 143) c a,
    doc := "of a subset and a set of subsets of a type: it is obtained from the members by complements and countable unions (Mathlib `MeasurableSpace.GenerateMeasurable`)" },
  { phrase := phrase!"open in the topology generated by $v$", prenominal := false, ty := SP,
    pred := close <| lamT (SP ⟶ .prop) (fun _ => tt) fun c => lamT SP (fun _ => tt) fun a => k2 (C0 + 144) c a,
    doc := "of a subset and a set of subsets of a type: it is obtained from the members by finite intersections and unions (Mathlib `TopologicalSpace.GenerateOpen`)" },
  { phrase := phrase!"in the dynkin system generated by $v$", prenominal := false, ty := SP,
    pred := close <| lamT (SP ⟶ .prop) (fun _ => tt) fun c => lamT SP (fun _ => tt) fun a => k2 (C0 + 145) c a,
    doc := "of a subset and a set of subsets of a type: it is obtained from the members by complements and countable disjoint unions (Mathlib `MeasurableSpace.DynkinSystem.GenerateHas`)" },
  { phrase := phrase!"in the filter generated by $v$", prenominal := false, ty := SP,
    pred := close <| lamT (SP ⟶ .prop) (fun _ => tt) fun c => lamT SP (fun _ => tt) fun a => k2 (C0 + 146) c a,
    doc := "of a subset and a set of subsets of a type: it contains a finite intersection of members (Mathlib `Filter.GenerateSets`)" },
  { phrase := phrase!"in the countably generated filter of $v$", prenominal := false, ty := SP,
    pred := close <| lamT (SP ⟶ .prop) (fun _ => tt) fun c => lamT SP (fun _ => tt) fun a => k2 (C0 + 147) c a,
    doc := "of a subset and a set of subsets of a type: it contains a countable intersection of members (Mathlib `Filter.CountableGenerateSets`)" },
  { phrase := phrase!"stable under directed suprema from $v$", prenominal := false, ty := SP,
    pred := close <| lamT (SP ⟶ .prop) (fun _ => tt) fun c => lamT SP (fun _ => tt) fun a => k2 (C0 + 148) c a,
    doc := "of a subset of a preordered set and a set of subsets: it contains the least upper bound of every directed nonempty member that lies in it (Mathlib `DirSupClosedOn`)" },
  { phrase := phrase!"inaccessible by directed suprema from $v$", prenominal := false, ty := SP,
    pred := close <| lamT (SP ⟶ .prop) (fun _ => tt) fun c => lamT SP (fun _ => tt) fun a => k2 (C0 + 149) c a,
    doc := "of a subset of a preordered set and a set of subsets: a directed nonempty member whose least upper bound lies in it meets it (Mathlib `DirSupInaccOn`)" },
  { phrase := phrase!"algebraically independent", prenominal := true, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun v => app (lift (.constAt (C0 + 129) [P, Q, .par 2])) v,
    doc := "of a family of elements of a commutative algebra over a commutative ring: no nonzero polynomial over the ring vanishes at it (Mathlib `AlgebraicIndependent R x`)" },
  { phrase := phrase!"transcendence-generating", prenominal := true, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun v => app (lift (.constAt (C0 + 130) [P, Q, .par 2])) v,
    doc := "of a family of elements of a commutative algebra over a commutative ring: a transcendence basis, an algebraically independent family that is maximal among such (Mathlib `IsTranscendenceBasis R x`)" },
  { phrase := phrase!"orthogonally idempotent", prenominal := true, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun a => kk1 (C0 + 131) a,
    doc := "of a family of elements of a ring: each is idempotent and the product of two different members is `0` (Mathlib `OrthogonalIdempotents`)" },
  { phrase := phrase!"completely orthogonally idempotent", prenominal := true, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun a => kk1 (C0 + 132) a,
    doc := "of a finite family of elements of a ring: orthogonally idempotent with sum `1` (Mathlib `CompleteOrthogonalIdempotents`)" },
  { phrase := phrase!"convexly independent", prenominal := true, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun a => kk1 (C0 + 133) a,
    doc := "of a family of points of a real normed space: no member lies in the convex hull of the others (Mathlib `ConvexIndependent ℝ`)" },
  { phrase := phrase!"minimal for $v$ on $v$", prenominal := false, ty := P,
    pred := close <| lamT PQ (fun _ => tt) fun f => lamT SP (fun _ => tt) fun a => lamT P (fun _ => tt) fun i => app (kk2 (C0 + 134) f a) i,
    doc := "of an index, a map into an ordered set and a set of indices: the index is in the set and no index of the set has a strictly smaller value (Mathlib `MinimalFor`)" },
  { phrase := phrase!"maximal for $v$ on $v$", prenominal := false, ty := P,
    pred := close <| lamT PQ (fun _ => tt) fun f => lamT SP (fun _ => tt) fun a => lamT P (fun _ => tt) fun i => app (kk2 (C0 + 135) f a) i,
    doc := "of an index, a map into an ordered set and a set of indices: the index is in the set and no index of the set has a strictly larger value (Mathlib `MaximalFor`)" },
  { phrase := phrase!"in meromorphic normal form at $v$", prenominal := false, ty := PQ,
    pred := close <| lamT P (fun _ => tt) fun x => lamT PQ (fun _ => tt) fun f => kk2 (C0 + 113) f x,
    doc := "of a map from a nontrivially normed field to a normed space over it: near the point it vanishes identically, or it is a power of `z - x` times an analytic map that does not vanish at the point (Mathlib `MeromorphicNFAt`)" },
  { phrase := phrase!"in meromorphic normal form on $v$", prenominal := false, ty := PQ,
    pred := close <| lamT SP (fun _ => tt) fun a => lamT PQ (fun _ => tt) fun f => kk2 (C0 + 114) f a,
    doc := "of a map from a nontrivially normed field to a normed space over it and a set: in meromorphic normal form at every point of the set (Mathlib `MeromorphicNFOn`)" },
  { phrase := phrase!"continuously polynomial at $v$", prenominal := false, ty := PQ,
    pred := close <| lamT P (fun _ => tt) fun x => lamT PQ (fun _ => tt) fun f => app2 (lift (.constAt (C0 + 120) [P, Q, .par 2])) f x,
    doc := "of a map between normed spaces over a nontrivially normed field and a point: near the point it is the sum of a formal power series with finitely many terms (Mathlib `CPolynomialAt`)" },
  { phrase := phrase!"continuously polynomial on $v$", prenominal := false, ty := PQ,
    pred := close <| lamT SP (fun _ => tt) fun a => lamT PQ (fun _ => tt) fun f => app2 (lift (.constAt (C0 + 121) [P, Q, .par 2])) f a,
    doc := "of a map between normed spaces over a nontrivially normed field and a set: continuously polynomial at every point of the set (Mathlib `CPolynomialOn`)" },
  { phrase := phrase!"with symmetric second derivative at $v$", prenominal := false, ty := PQ,
    pred := close <| lamT P (fun _ => tt) fun x => lamT PQ (fun _ => tt) fun f => app2 (lift (.constAt (C0 + 122) [P, Q, .par 2])) f x,
    doc := "of a map between normed spaces over a nontrivially normed field and a point: the second derivative at the point is a symmetric bilinear map (Mathlib `IsSymmSndFDerivAt`)" },
  { phrase := phrase!"with symmetric second derivative at $v$ within $v$", prenominal := false, ty := PQ,
    pred := close <| lamT P (fun _ => tt) fun x => lamT SP (fun _ => tt) fun a => lamT PQ (fun _ => tt) fun f => app (app2 (lift (.constAt (C0 + 123) [P, Q, .par 2])) f a) x,
    doc := "of a map between normed spaces over a nontrivially normed field, a set and a point: the second derivative along the set at the point is a symmetric bilinear map (Mathlib `IsSymmSndFDerivWithinAt`)" },
  { phrase := phrase!"line-differentiable at $v$ along $v$", prenominal := false, ty := PQ,
    pred := close <| lamT P (fun _ => tt) fun x => lamT P (fun _ => tt) fun v => lamT PQ (fun _ => tt) fun f => app (app2 (lift (.constAt (C0 + 124) [P, Q, .par 2])) f x) v,
    doc := "of a map between normed spaces over a nontrivially normed field, a point and a direction: `t ↦ f (x + t v)` is differentiable at `0` (Mathlib `LineDifferentiableAt`)" },
  { phrase := phrase!"line-differentiable at $v$ along $v$ within $v$", prenominal := false, ty := PQ,
    pred := close <| lamT P (fun _ => tt) fun x => lamT P (fun _ => tt) fun v => lamT SP (fun _ => tt) fun a => lamT PQ (fun _ => tt) fun f => app (app (app2 (lift (.constAt (C0 + 125) [P, Q, .par 2])) f a) x) v,
    doc := "of a map between normed spaces over a nontrivially normed field, a point, a direction and a set: `t ↦ f (x + t v)` is differentiable at `0` along the times at which `x + t v` is in the set (Mathlib `LineDifferentiableWithinAt`)" },
  { phrase := phrase!"with line derivative $v$ at $v$ along $v$", prenominal := false, ty := PQ,
    pred := close <| lamT Q (fun _ => tt) fun d => lamT P (fun _ => tt) fun x => lamT P (fun _ => tt) fun v => lamT PQ (fun _ => tt) fun f => app (app (app2 (lift (.constAt (C0 + 126) [P, Q, .par 2])) f d) x) v,
    doc := "of a map between normed spaces over a nontrivially normed field, a vector, a point and a direction: `t ↦ f (x + t v)` has the derivative `d` at `0` (Mathlib `HasLineDerivAt`)" },
  { phrase := phrase!"with line derivative $v$ at $v$ along $v$ within $v$", prenominal := false, ty := PQ,
    pred := close <| lamT Q (fun _ => tt) fun d => lamT P (fun _ => tt) fun x => lamT P (fun _ => tt) fun v => lamT SP (fun _ => tt) fun a => lamT PQ (fun _ => tt) fun f => app (app (app (app2 (lift (.constAt (C0 + 127) [P, Q, .par 2])) f d) a) x) v,
    doc := "of a map between normed spaces over a nontrivially normed field, a vector, a point, a direction and a set: the same along the times at which `x + t v` is in the set (Mathlib `HasLineDerivWithinAt`)" },
  { phrase := phrase!"isomorphic as an object to $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun y => lamT P (fun _ => tt) fun x => k2 (C0 + 75) x y,
    doc := "of two objects of a category: there is an isomorphism between them (Mathlib `CategoryTheory.IsIsomorphic`)" },
  { phrase := phrase!"linked to $v$ through a morphism", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun y => lamT P (fun _ => tt) fun x => k2 (C0 + 76) x y,
    doc := "of two objects of a category: there is a morphism from one of them to the other (Mathlib `CategoryTheory.Zag`)" },
  { phrase := phrase!"linked to $v$ through a zigzag", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun y => lamT P (fun _ => tt) fun x => k2 (C0 + 77) x y,
    doc := "of two objects of a category: a finite chain of morphisms in either direction joins them (Mathlib `CategoryTheory.Zigzag`)" },
  { phrase := phrase!"with a binary product with $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun y => lamT P (fun _ => tt) fun x => k2 (C0 + 78) x y,
    doc := "of two objects of a category: they have a product (Mathlib `CategoryTheory.Limits.HasBinaryProduct`)" },
  { phrase := phrase!"with a binary coproduct with $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun y => lamT P (fun _ => tt) fun x => k2 (C0 + 79) x y,
    doc := "of two objects of a category: they have a coproduct (Mathlib `CategoryTheory.Limits.HasBinaryCoproduct`)" },
  { phrase := phrase!"with a binary biproduct with $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun y => lamT P (fun _ => tt) fun x => k2 (C0 + 80) x y,
    doc := "of two objects of a category with zero morphisms: they have a biproduct (Mathlib `CategoryTheory.Limits.HasBinaryBiproduct`)" },
  { phrase := phrase!"with a disjoint coproduct with $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun y => lamT P (fun _ => tt) fun x => k2 (C0 + 81) x y,
    doc := "of two objects of a category: they have a coproduct whose inclusions are monomorphisms with an initial pullback (Mathlib `CategoryTheory.Limits.BinaryCoproductDisjoint`)" },
  { phrase := phrase!"of projective dimension less than $v$", prenominal := false, ty := P,
    pred := close <| lamT .real (fun _ => tt) fun n => lamT P (fun _ => tt) fun x => k2 (C0 + 82) n x,
    doc := "of an object of an abelian category and a number `n`: the `Ext` groups from it vanish in the degrees from `n` on (Mathlib `CategoryTheory.HasProjectiveDimensionLT`)" },
  { phrase := phrase!"of projective dimension at most $v$", prenominal := false, ty := P,
    pred := close <| lamT .real (fun _ => tt) fun n => lamT P (fun _ => tt) fun x => k2 (C0 + 83) n x,
    doc := "of an object of an abelian category and a number `n`: the `Ext` groups from it vanish in the degrees above `n` (Mathlib `CategoryTheory.HasProjectiveDimensionLE`)" },
  { phrase := phrase!"of injective dimension less than $v$", prenominal := false, ty := P,
    pred := close <| lamT .real (fun _ => tt) fun n => lamT P (fun _ => tt) fun x => k2 (C0 + 84) n x,
    doc := "of an object of an abelian category and a number `n`: the `Ext` groups to it vanish in the degrees from `n` on (Mathlib `CategoryTheory.HasInjectiveDimensionLT`)" },
  { phrase := phrase!"of injective dimension at most $v$", prenominal := false, ty := P,
    pred := close <| lamT .real (fun _ => tt) fun n => lamT P (fun _ => tt) fun x => k2 (C0 + 85) n x,
    doc := "of an object of an abelian category and a number `n`: the `Ext` groups to it vanish in the degrees above `n` (Mathlib `CategoryTheory.HasInjectiveDimensionLE`)" },
  { phrase := phrase!"with a coproduct", prenominal := false, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun a => kk1 (C0 + 100) a,
    doc := "of a family of objects of a category: it has a coproduct (Mathlib `CategoryTheory.Limits.HasCoproduct`)" },
  { phrase := phrase!"with a product", prenominal := false, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun a => kk1 (C0 + 101) a,
    doc := "of a family of objects of a category: it has a product (Mathlib `CategoryTheory.Limits.HasProduct`)" },
  { phrase := phrase!"with a biproduct", prenominal := false, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun a => kk1 (C0 + 102) a,
    doc := "of a family of objects of a category with zero morphisms: it has a biproduct (Mathlib `CategoryTheory.Limits.HasBiproduct`)" },
  { phrase := phrase!"with a disjoint coproduct", prenominal := false, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun a => kk1 (C0 + 103) a,
    doc := "of a family of objects of a category: it has a coproduct whose inclusions are monomorphisms with initial pairwise pullbacks (Mathlib `CategoryTheory.Limits.CoproductDisjoint`)" },
  { phrase := phrase!"hom-orthogonal", prenominal := true, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun a => kk1 (C0 + 104) a,
    doc := "of a family of objects of a category: every two morphisms between two different members are equal (Mathlib `CategoryTheory.HomOrthogonal`)" },
  { phrase := phrase!"pairwise disjoint", prenominal := true, ty := P ⟶ SQ,
    pred := close <| lamT (P ⟶ SQ) (fun _ => tt) fun a => kk1 (C0 + 7) a,
    doc := "of a family of subsets: two members at different indices have no common element (Mathlib `Set.PairwiseDisjoint Set.univ A`)" },
  { phrase := phrase!"locally finite", prenominal := true, ty := P ⟶ SQ,
    pred := close <| lamT (P ⟶ SQ) (fun _ => tt) fun a => kk1 (C0 + 8) a,
    doc := "of a family of subsets of a topological space: every point has a neighbourhood that meets only finitely many members (Mathlib `LocallyFinite`)" },
  { phrase := phrase!"directed", prenominal := true, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun a => kk1 (C0 + 9) a,
    doc := "of a family of elements of a preorder: every two members have a member above both (Mathlib `Directed (· ≤ ·)`)" },
  -- (verbs: `$a$ commutes with $b$`, `$f$ maps $A$ into $B$`)
  { phrase := phrase!"commutes with $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun b => lamT P (fun _ => tt) fun a => k2 (C0 + 17) a b,
    doc := "of two elements of a type with a multiplication: `a b = b a` (Mathlib `Commute a b`)" },
  { phrase := phrase!"maps $v$ into $v$", prenominal := false, ty := PQ,
    pred := close <| lamT SP (fun _ => tt) fun a => lamT SQ (fun _ => tt) fun b => lamT PQ (fun _ => tt) fun f => app (kk2 (C0 + 18) a b) f,
    doc := "of a map and two sets: the image of the first is in the second (Mathlib `Set.MapsTo f A B`)" },
  -- (calculus of maps between normed spaces over a nontrivially normed field)
  { phrase := phrase!"differentiable at $v$", prenominal := false, ty := PQ,
    pred := close <| lamT P (fun _ => tt) fun x => lamT PQ (fun _ => tt) fun f => app2 (lift (.constAt (C0 + 21) [P, Q, .par 2])) f x,
    doc := "of a map between normed spaces over a nontrivially normed field: it has a derivative (a continuous linear map) at the point (Mathlib `DifferentiableAt 𝕜`)" },
  { phrase := phrase!"differentiable at $v$ within $v$", prenominal := false, ty := PQ,
    pred := close <| lamT P (fun _ => tt) fun x => lamT SP (fun _ => tt) fun a => lamT PQ (fun _ => tt) fun f =>
      app (app2 (lift (.constAt (C0 + 22) [P, Q, .par 2])) f a) x,
    doc := "of a map between normed spaces over a nontrivially normed field: it has a derivative at the point along the set (Mathlib `DifferentiableWithinAt 𝕜`)" },
  { phrase := phrase!"differentiable on $v$", prenominal := false, ty := PQ,
    pred := close <| lamT SP (fun _ => tt) fun a => lamT PQ (fun _ => tt) fun f => app2 (lift (.constAt (C0 + 23) [P, Q, .par 2])) f a,
    doc := "of a map between normed spaces over a nontrivially normed field: differentiable at every point of the set within it (Mathlib `DifferentiableOn 𝕜`)" },
  { phrase := phrase!"analytic at $v$", prenominal := false, ty := PQ,
    pred := close <| lamT P (fun _ => tt) fun x => lamT PQ (fun _ => tt) fun f => app2 (lift (.constAt (C0 + 24) [P, Q, .par 2])) f x,
    doc := "of a map between normed spaces over a nontrivially normed field: a convergent power series near the point (Mathlib `AnalyticAt 𝕜`)" },
  { phrase := phrase!"analytic at $v$ within $v$", prenominal := false, ty := PQ,
    pred := close <| lamT P (fun _ => tt) fun x => lamT SP (fun _ => tt) fun a => lamT PQ (fun _ => tt) fun f =>
      app (app2 (lift (.constAt (C0 + 25) [P, Q, .par 2])) f a) x,
    doc := "of a map between normed spaces over a nontrivially normed field: a power series converging to it on the set near the point (Mathlib `AnalyticWithinAt 𝕜`)" },
  { phrase := phrase!"agrees with $v$ on $v$", prenominal := false, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun g => lamT SP (fun _ => tt) fun a => lamT PQ (fun _ => tt) fun f => app (kk2 (C0 + 27) f g) a,
    doc := "of two maps and a set: they have the same value at every point of the set (Mathlib `Set.EqOn f g A`); also `$f$ and $g$ agree on $A$`, `coincide on`" },
  { phrase := phrase!"meromorphic at $v$", prenominal := false, ty := PQ,
    pred := close <| lamT P (fun _ => tt) fun x => lamT PQ (fun _ => tt) fun f => kk2 (C0 + 30) f x,
    doc := "of a map from a nontrivially normed field to a normed space over it: a power of `z - x` times it is analytic at the point (Mathlib `MeromorphicAt`)" },
  { phrase := phrase!"meromorphic on $v$", prenominal := false, ty := PQ,
    pred := close <| lamT SP (fun _ => tt) fun a => lamT PQ (fun _ => tt) fun f => kk2 (C0 + 31) f a,
    doc := "of a map from a nontrivially normed field to a normed space over it: meromorphic at every point of the set (Mathlib `MeromorphicOn`)" },
  { phrase := phrase!"meromorphic", prenominal := true, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun f => kk1 (C0 + 32) f,
    doc := "of a map from a nontrivially normed field to a normed space over it: meromorphic at every point (Mathlib `Meromorphic`)" },
  { phrase := phrase!"strictly differentiable at $v$ with derivative $v$", prenominal := false, ty := PQ,
    pred := close <| lamT P (fun _ => tt) fun x => lamT Q (fun _ => tt) fun d => lamT PQ (fun _ => tt) fun f => app (kk2 (C0 + 34) f d) x,
    doc := "of a map from a nontrivially normed field to a normed space over it: `f y - f z = (y - z) • d + o(y - z)` near the point (Mathlib `HasStrictDerivAt f d x`)" },
  { phrase := phrase!"differentiable in $v$ up to the boundary", prenominal := false, ty := PQ,
    pred := close <| lamT SP (fun _ => tt) fun a => lamT PQ (fun _ => tt) fun f => app2 (lift (.constAt (C0 + 35) [P, Q, .par 2])) f a,
    doc := "of a map between normed spaces over a nontrivially normed field (Mathlib `DiffContOnCl 𝕜 f s`)" },
  { phrase := phrase!"linearly independent", prenominal := true, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun v => app (lift (.constAt (C0 + 36) [P, Q, .par 2])) v,
    doc := "of a family of vectors of a module over a ring: no nontrivial finite linear combination of its members is zero (Mathlib `LinearIndependent R v`)" },
  { phrase := phrase!"linearly independent on $v$", prenominal := false, ty := PQ,
    pred := close <| lamT SP (fun _ => tt) fun a => lamT PQ (fun _ => tt) fun v => app2 (lift (.constAt (C0 + 37) [P, Q, .par 2])) v a,
    doc := "of a family of vectors of a module over a ring and a set of indices: the family at these indices is linearly independent (Mathlib `LinearIndepOn R v s`)" },
  { phrase := phrase!"sup-independent", prenominal := true, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun a => kk1 (C0 + 38) a,
    doc := "of a family of elements of a complete lattice: each member is disjoint from the supremum of the others (Mathlib `iSupIndep`)" },
  { phrase := phrase!"commutes additively with $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun b => lamT P (fun _ => tt) fun a => k2 (C0 + 39) a b,
    doc := "of two elements of a type with an addition: `a + b = b + a` (Mathlib `AddCommute a b`)" },
  { phrase := phrase!"differentiable", prenominal := true, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun f => app (lift (.constAt (C0 + 26) [P, Q, .par 2])) f,
    doc := "of a map between normed spaces over a nontrivially normed field: differentiable at every point (Mathlib `Differentiable 𝕜`)" }]
-- «SegA4: notions»
def notions : List Notion := [
  { name := phrase!"gradient of $v$ at $v$", ty := (P ⟶ .real) ⟶ P ⟶ P, value := .constAt (C0 + 198) [P],
    doc := "of a real function on a real Hilbert space and a point: the vector whose inner product is the derivative at the point, `0` where there is none (Mathlib `gradient f x`)" },
  { name := phrase!"gradient of $v$ within $v$ at $v$", ty := (P ⟶ .real) ⟶ SP ⟶ P ⟶ P, value := .constAt (C0 + 199) [P],
    doc := "of a real function on a real Hilbert space, a set and a point: the gradient along the set (Mathlib `gradientWithin f s x`)" },
  { name := phrase!"grade of $v$", ty := P ⟶ Q, value := .constAt (C0 + 195) [P, Q],
    doc := "of an element of a graded order: its grade, an element of the preordered set of the grades (Mathlib `grade`)" },
  { name := phrase!"line derivative of $v$ at $v$ along $v$", ty := PQ ⟶ P ⟶ P ⟶ Q, value := .constAt (C0 + 188) [P, Q, .par 2],
    doc := "of a map between normed spaces over a nontrivially normed field, a point and a direction: the derivative at `0` of `t ↦ f (x + t v)`, `0` where there is none (Mathlib `lineDeriv`)" },
  { name := phrase!"exponent set of $v$", ty := POL ⟶ (.real ⟶ .prop), value := .constAt (C0 + 193) [P],
    doc := "of a polynomial: the degrees of its nonzero terms (Mathlib `Polynomial.support`)" },
  { name := phrase!"birkhoff sum of $v$ along $v$ of length $v$ at $v$", ty := PQ ⟶ (P ⟶ P) ⟶ .real ⟶ P ⟶ Q, value := close <| lamT PQ (fun _ => tt) fun g => lamT (P ⟶ P) (fun _ => tt) fun f => lamT .real (fun _ => tt) fun n => lamT P (fun _ => tt) fun x => app (app (kk2 (C0 + 194) f g) n) x,
    doc := "of an observable `g`, a map `f` of a type to itself, a natural number `n` and a point: `g x + g (f x) + … + g (f^(n-1) x)` (Mathlib `birkhoffSum`)" },
  { name := phrase!"multiplicative absolute value of $v$", ty := P ⟶ P, value := .constAt (C0 + 181) [P],
    doc := "of an element of a group with a lattice order: the join of the element and its inverse (Mathlib `mabs`)" },
  { name := phrase!"logarithmic derivative of $v$ at $v$", ty := (P ⟶ P) ⟶ P ⟶ P, value := .constAt (C0 + 182) [P],
    doc := "of a map of a nontrivially normed field to itself and a point: `f'(x) / f(x)` (Mathlib `logDeriv`)" },
  { name := phrase!"infimum of $v$ over the finite set $v$", ty := PQ ⟶ SP ⟶ Q, value := .constAt (C0 + 152) [P, Q],
    doc := "of a map into a meet-semilattice with a greatest element and a finite set of indices: the greatest lower bound of the values, the greatest element where the set is empty (Mathlib `Finset.inf`)" },
  { name := phrase!"supremum of $v$ over the nonempty finite set $v$", ty := PQ ⟶ SP ⟶ Q, value := .constAt (C0 + 153) [P, Q],
    doc := "of a map into a join-semilattice and a nonempty finite set of indices: the least upper bound of the values (Mathlib `Finset.sup'`)" },
  { name := phrase!"infimum of $v$ over the nonempty finite set $v$", ty := PQ ⟶ SP ⟶ Q, value := .constAt (C0 + 154) [P, Q],
    doc := "of a map into a meet-semilattice and a nonempty finite set of indices: the greatest lower bound of the values (Mathlib `Finset.inf'`)" },
  { name := phrase!"gcd of $v$ over the finite set $v$", ty := PQ ⟶ SP ⟶ Q, value := .constAt (C0 + 155) [P, Q],
    doc := "of a map into a normalized GCD domain and a finite set of indices: the normalized greatest common divisor of the values (Mathlib `Finset.gcd`)" },
  { name := phrase!"lcm of $v$ over the finite set $v$", ty := PQ ⟶ SP ⟶ Q, value := .constAt (C0 + 156) [P, Q],
    doc := "of a map into a normalized GCD domain and a finite set of indices: the normalized least common multiple of the values (Mathlib `Finset.lcm`)" },
  { name := phrase!"multiplicative energy of $v$ and $v$", ty := SP ⟶ SP ⟶ .real, value := .constAt (C0 + 158) [P],
    doc := "of two finite subsets of a type with a multiplication: the number of quadruples `(a₁, a₂, b₁, b₂)` with `a₁ b₁ = a₂ b₂` (Mathlib `Finset.mulEnergy`)" },
  { name := phrase!"additive energy of $v$ and $v$", ty := SP ⟶ SP ⟶ .real, value := .constAt (C0 + 159) [P],
    doc := "of two finite subsets of a type with an addition: the number of quadruples `(a₁, a₂, b₁, b₂)` with `a₁ + b₁ = a₂ + b₂` (Mathlib `Finset.addEnergy`)" },
  { name := phrase!"representation count of $v$ as a product from $v$ and $v$", ty := P ⟶ SP ⟶ SP ⟶ .real, value := .constAt (C0 + 160) [P],
    doc := "of an element and two finite subsets of a group: the number of pairs `(a, b)` of the two sets with `a b⁻¹ = x` (Mathlib `Finset.convolution`)" },
  { name := phrase!"representation count of $v$ as a sum from $v$ and $v$", ty := P ⟶ SP ⟶ SP ⟶ .real, value := .constAt (C0 + 161) [P],
    doc := "of an element and two finite subsets of an additive group: the number of pairs `(a, b)` of the two sets with `a - b = x` (Mathlib `Finset.addConvolution`)" },
  { name := phrase!"top member of the nonempty finite set $v$", ty := SP ⟶ P, value := .constAt (C0 + 162) [P],
    doc := "of a nonempty finite subset of a linearly ordered set (Mathlib `Finset.max'`)" },
  { name := phrase!"bottom member of the nonempty finite set $v$", ty := SP ⟶ P, value := .constAt (C0 + 163) [P],
    doc := "of a nonempty finite subset of a linearly ordered set (Mathlib `Finset.min'`)" },
  { name := phrase!"irreducible-component system of $v$", ty := SP ⟶ (SP ⟶ .prop), value := .constAt (C0 + 150) [P],
    doc := "of a topological space: its maximal irreducible closed subsets (Mathlib `irreducibleComponents`)" },
  { name := phrase!"constructible subbasis of $v$", ty := SP ⟶ (SP ⟶ .prop), value := .constAt (C0 + 151) [P],
    doc := "of a topological space: the compact open sets and their complements (Mathlib `constructibleTopologySubbasis`)" },
  { name := phrase!"trailing coefficient of $v$ at $v$", ty := PQ ⟶ P ⟶ Q, value := .constAt (C0 + 115) [P, Q],
    doc := "of a map from a nontrivially normed field to a normed space over it and a point: the value at the point of the analytic factor of the map, `0` where the map is not meromorphic there (Mathlib `meromorphicTrailingCoeffAt`)" },
  { name := phrase!"slope of $v$ from $v$ at $v$", ty := PQ ⟶ P ⟶ P ⟶ Q, value := .constAt (C0 + 116) [P, Q],
    doc := "of a map from a nontrivially normed field to a normed space over it and two points: `(f b - f a) / (b - a)`, and the derivative at `a` where `b = a` (Mathlib `dslope`)" },
  { name := phrase!"order of vanishing of $v$ at $v$", ty := PQ ⟶ P ⟶ .real, value := .constAt (C0 + 117) [P, Q],
    doc := "of a map from a nontrivially normed field to a normed space over it and a point: the order of the zero of the map at the point, `0` where it is not analytic or vanishes identically nearby (Mathlib `analyticOrderNatAt`)" },
  { name := phrase!"value at $v$ of the meromorphic normal form of $v$ at $v$", ty := P ⟶ PQ ⟶ P ⟶ Q, value := .constAt (C0 + 118) [P, Q],
    doc := "of a map from a nontrivially normed field to a normed space over it and two points: the map changed at the second point so that it is in normal form there (Mathlib `toMeromorphicNFAt`)" },
  { name := phrase!"value at $v$ of the meromorphic normal form of $v$ on $v$", ty := P ⟶ PQ ⟶ SP ⟶ Q, value := .constAt (C0 + 119) [P, Q],
    doc := "of a map from a nontrivially normed field to a normed space over it, a point and a set: the map changed on the set so that it is in normal form on it (Mathlib `toMeromorphicNFOn`)" },
  { name := phrase!"line derivative of $v$ within $v$ at $v$ along $v$", ty := PQ ⟶ SP ⟶ P ⟶ P ⟶ Q, value := .constAt (C0 + 128) [P, Q, .par 2],
    doc := "of a map between normed spaces over a nontrivially normed field, a set, a point and a direction: the derivative at `0` of `t ↦ f (x + t v)` along the times at which `x + t v` is in the set, `0` where there is none (Mathlib `lineDerivWithin`)" },
  { name := phrase!"chosen separator of $v$", ty := SP ⟶ P, value := .constAt (C0 + 86) [P],
    doc := "of a category with separator (Mathlib `CategoryTheory.separator`)" },
  { name := phrase!"chosen coseparator of $v$", ty := SP ⟶ P, value := .constAt (C0 + 87) [P],
    doc := "of a category with coseparator (Mathlib `CategoryTheory.coseparator`)" },
  { name := phrase!"chosen detector of $v$", ty := SP ⟶ P, value := .constAt (C0 + 88) [P],
    doc := "of a category with detector (Mathlib `CategoryTheory.detector`)" },
  { name := phrase!"chosen codetector of $v$", ty := SP ⟶ P, value := .constAt (C0 + 89) [P],
    doc := "of a category with codetector (Mathlib `CategoryTheory.codetector`)" },
  { name := phrase!"subobject classifier of $v$", ty := SP ⟶ P, value := .constAt (C0 + 90) [P],
    doc := "of a category with subobject classifier: the object of truth values (Mathlib `CategoryTheory.HasSubobjectClassifier.Ω`)" },
  { name := phrase!"domain of the truth morphism of $v$", ty := SP ⟶ P, value := .constAt (C0 + 91) [P],
    doc := "of a category with subobject classifier: the source of the morphism `true`, a terminal object (Mathlib `CategoryTheory.HasSubobjectClassifier.Ω₀`)" },
  { name := phrase!"upper bound of the objects $v$ and $v$", ty := P ⟶ P ⟶ P, value := .constAt (C0 + 92) [P],
    doc := "of two objects of a filtered category: a chosen object with a morphism from each (Mathlib `CategoryTheory.IsFiltered.max`)" },
  { name := phrase!"lower bound of the objects $v$ and $v$", ty := P ⟶ P ⟶ P, value := .constAt (C0 + 93) [P],
    doc := "of two objects of a cofiltered category: a chosen object with a morphism to each (Mathlib `CategoryTheory.IsCofiltered.min`)" },
  { name := phrase!"triple upper bound of $v$ with $v$ and $v$", ty := P ⟶ P ⟶ P ⟶ P, value := .constAt (C0 + 94) [P],
    doc := "of three objects of a filtered category: a chosen object with a morphism from each (Mathlib `CategoryTheory.IsFiltered.max₃`)" },
  { name := phrase!"chosen injective object under $v$", ty := P ⟶ P, value := .constAt (C0 + 95) [P],
    doc := "of an object of a category with enough injectives: an injective object with a monomorphism from it (Mathlib `CategoryTheory.Injective.under`)" },
  { name := phrase!"chosen projective object over $v$", ty := P ⟶ P, value := .constAt (C0 + 96) [P],
    doc := "of an object of a category with enough projectives: a projective object with an epimorphism to it (Mathlib `CategoryTheory.Projective.over`)" },
  { name := phrase!"coproduct of the members of $v$", ty := PQ ⟶ Q, value := .constAt (C0 + 97) [P, Q],
    doc := "of a family of objects of a category with coproducts (Mathlib `∐ X`) (Mathlib `CategoryTheory.Limits.sigmaObj`)" },
  { name := phrase!"product of the members of $v$", ty := PQ ⟶ Q, value := .constAt (C0 + 98) [P, Q],
    doc := "of a family of objects of a category with products (Mathlib `∏ᶜ X`) (Mathlib `CategoryTheory.Limits.piObj`)" },
  { name := phrase!"biproduct of the members of $v$", ty := PQ ⟶ Q, value := .constAt (C0 + 99) [P, Q],
    doc := "of a finite family of objects of a category with zero morphisms and finite biproducts (Mathlib `⨁ X`) (Mathlib `CategoryTheory.Limits.biproduct`)" },
  { name := phrase!"content of $v$", ty := POL ⟶ P, value := .constAt (C0 + 0) [P],
    doc := "of a polynomial over a normalized GCD domain: the normalized greatest common divisor of its coefficients (Mathlib `Polynomial.content`)" },
  { name := phrase!"primitive part of $v$", ty := POL ⟶ POL, value := .constAt (C0 + 1) [P],
    doc := "of a polynomial over a normalized GCD domain: the polynomial divided by its content, `1` for the zero polynomial (Mathlib `Polynomial.primPart`)" },
  { name := phrase!"radical of the element $v$", ty := P ⟶ P, value := .constAt (C0 + 2) [P],
    doc := "of an element of a commutative ring with unique factorization and normal associates: the product of its normalized prime factors (Mathlib `UniqueFactorizationMonoid.radical`)" },
  { name := phrase!"argmin of $v$", ty := PQ ⟶ P, value := .constAt (C0 + 3) [P, Q],
    doc := "of a map from a nonempty set to a well-founded ordered set: a point at which no value is less (Mathlib `Function.argmin`)" },
  { name := phrase!"period of $v$ under $v$", ty := P ⟶ Q ⟶ .real,
    value := close <| lamT P (fun _ => tt) fun x => lamT Q (fun _ => tt) fun g => app2 (kk (C0 + 4)) g x,
    doc := "of a point of an action set under an element of the group: the least `n > 0` with `g^n • x = x`, `0` where there is none (Mathlib `MulAction.period g x`)" },
  { name := phrase!"chosen preimage of $v$ under $v$ in $v$", ty := Q ⟶ PQ ⟶ SP ⟶ P, value := .constAt (C0 + 5) [P, Q],
    doc := "of a point `y` under a map `f` from a nonempty set, in a subset `A`: a point of `A` that `f` sends to `y`, where there is one (Mathlib `Function.invFunOn f A y`)" },
  { name := phrase!"chosen greatest common divisor of $v$ and $v$", ty := P ⟶ P ⟶ P, value := .constAt (C0 + 6) [P],
    doc := "of two elements of a Bézout ring: a generator of the ideal that they span (Mathlib `IsBezout.gcd`)" },
  { name := phrase!"product of the objects $v$ and $v$", ty := P ⟶ P ⟶ P, value := .constAt (C0 + 47) [P],
    doc := "of two objects of a category with binary products (Mathlib `X ⨯ Y`, `CategoryTheory.Limits.prod`)" },
  { name := phrase!"coproduct of the objects $v$ and $v$", ty := P ⟶ P ⟶ P, value := .constAt (C0 + 48) [P],
    doc := "of two objects of a category with binary coproducts (Mathlib `X ⨿ Y`, `CategoryTheory.Limits.coprod`)" },
  { name := phrase!"biproduct of $v$ and $v$", ty := P ⟶ P ⟶ P, value := .constAt (C0 + 49) [P],
    doc := "of two objects of a category with zero morphisms and binary biproducts (Mathlib `X ⊞ Y`, `CategoryTheory.Limits.biprod`)" },
  { name := phrase!"tensor product of the objects $v$ and $v$", ty := P ⟶ P ⟶ P, value := .constAt (C0 + 50) [P],
    doc := "of two objects of a monoidal category (Mathlib `X ⊗ Y`, `CategoryTheory.MonoidalCategoryStruct.tensorObj`)" },
  { name := phrase!"unit object of $v$", ty := SP ⟶ P, value := .constAt (C0 + 51) [P],
    doc := "of a monoidal category (Mathlib `𝟙_ C`, `CategoryTheory.MonoidalCategoryStruct.tensorUnit`)" },
  { name := phrase!"terminal object of $v$", ty := SP ⟶ P, value := .constAt (C0 + 52) [P],
    doc := "of a category with terminal object: the chosen one (Mathlib `⊤_ C`, `CategoryTheory.Limits.terminal`)" },
  { name := phrase!"initial object of $v$", ty := SP ⟶ P, value := .constAt (C0 + 53) [P],
    doc := "of a category with initial object: the chosen one (Mathlib `⊥_ C`, `CategoryTheory.Limits.initial`)" },
  { name := phrase!"identity morphism of $v$", ty := P ⟶ cls (K0 + 4), value := .constAt (C0 + 42) [P],
    doc := "of an object of a category (Mathlib `𝟙 X`)" },
  { name := phrase!"indicator of $v$ on $v$ at $v$", ty := PQ ⟶ SP ⟶ P ⟶ Q, value := .constAt (C0 + 28) [P, Q],
    doc := "of a map into a type with zero, a set and a point: the value of the map at the point if it is in the set, and `0` otherwise (Mathlib `Set.indicator A f x`)" },
  { name := phrase!"multiplicative indicator of $v$ on $v$ at $v$", ty := PQ ⟶ SP ⟶ P ⟶ Q, value := .constAt (C0 + 29) [P, Q],
    doc := "of a map into a type with one, a set and a point: the value of the map at the point if it is in the set, and `1` otherwise (Mathlib `Set.mulIndicator A f x`)" },
  { name := phrase!"derivative of $v$ within $v$ at $v$", ty := PQ ⟶ SP ⟶ P ⟶ Q, value := .constAt (C0 + 33) [P, Q],
    doc := "of a map from a nontrivially normed field to a normed space over it: its derivative at the point along the set, `0` where there is none (Mathlib `derivWithin f s x`)" }]
-- «SegA4: notations»
def methods : List Method := [
  { ty := cls (K0 + 4), op := .fn w!"\\circ", const := C0 + 41, doc := "`g\\circ f` of morphisms of a category: first `f`, then `g` (Mathlib `f ≫ g`)" },
  { ty := P, op := .fn w!"@dvd", const := C0 + 16, doc := "`a\\mid b` in a monoid: `b = a c` for some `c` (Mathlib `Dvd.dvd`)" }]
end SegA4
#guard SegA4.K0 == SegF3.K0 + SegF3.classes.length
#guard SegA4.C0 == SegF3.C0 + SegF3.table.length

namespace SegA
/-- The number of the first class of the segment, and of its first constant. -/
def K0 : Nat := 830
def C0 : Nat := 951
-- «SegA: classes»
def classes : List TyCon := [
  { name := w!"charted space", lean := w!"ChartedSpace", args := [.par 1], needs := [13], argNeeds := [13] },  -- K0 + 0
  { name := w!"quiver", lean := w!"Leanify.Types.SmallQuiver" },  -- K0 + 1
  { name := w!"thin quiver", lean := w!"Leanify.Types.ThinQuiver", needs := [K0 + 1], prop := true },  -- K0 + 2
  { name := w!"quiver with reverse", lean := w!"Quiver.HasReverse", needs := [K0 + 1] },  -- K0 + 3
  { name := w!"quiver with involutive reverse", lean := w!"Quiver.HasInvolutiveReverse", needs := [K0 + 1], gives := [K0 + 3] },  -- K0 + 4
  { name := w!"arborescence", lean := w!"Quiver.Arborescence", needs := [K0 + 1] },  -- K0 + 5
  { name := w!"strongly connected quiver", lean := w!"Leanify.Types.StronglyConnectedQuiver", needs := [K0 + 1], prop := true },  -- K0 + 6
  { name := w!"strictly strongly connected quiver", lean := w!"Leanify.Types.SStronglyConnectedQuiver", needs := [K0 + 1], prop := true },  -- K0 + 7
  { name := w!"convex space", lean := w!"Convexity.ConvexSpace", args := [.real] },  -- K0 + 8
  { name := w!"convex distance", lean := w!"Convexity.IsConvexDist", needs := [K0 + 8, 15], prop := true },  -- K0 + 9
  { name := w!"bicategory", lean := w!"Leanify.Types.SmallBicategory" },  -- K0 + 10
  { name := w!"strict bicategory", lean := w!"CategoryTheory.Bicategory.Strict", needs := [K0 + 10], prop := true },  -- K0 + 11
  { name := w!"locally groupoidal bicategory", lean := w!"Leanify.Types.LocallyGroupoidBicategory", needs := [K0 + 10], prop := true },  -- K0 + 12
  { name := w!"locally discrete bicategory", lean := w!"Leanify.Types.LocallyDiscreteBicategory", needs := [K0 + 10], prop := true },  -- K0 + 13
  { name := w!"left action category", lean := w!"CategoryTheory.MonoidalCategory.MonoidalLeftAction", args := [.par 1], needs := [SegA4.K0 + 3], argNeeds := [SegA4.K0 + 3, SegA4.K0 + 7] },  -- K0 + 14
  { name := w!"right action category", lean := w!"CategoryTheory.MonoidalCategory.MonoidalRightAction", args := [.par 1], needs := [SegA4.K0 + 3], argNeeds := [SegA4.K0 + 3, SegA4.K0 + 7] },  -- K0 + 15
  { name := w!"enriched ordinary category", lean := w!"CategoryTheory.EnrichedOrdinaryCategory", args := [.par 1], needs := [SegA4.K0 + 3], argNeeds := [SegA4.K0 + 3, SegA4.K0 + 7] },  -- K0 + 16
  { name := w!"primcodable type", lean := w!"Primcodable" },  -- K0 + 17
  { name := w!"besicovitch coverings", lean := w!"HasBesicovitchCovering", needs := [15], prop := true },  -- K0 + 18
  { name := w!"measure", lean := w!"MeasureTheory.Measure", needs := [85] },  -- K0 + 19
  { name := w!"finite antidiagonals", lean := w!"Finset.HasAntidiagonal", needs := [6] },  -- K0 + 20
  { name := w!"finite multiplicative antidiagonals", lean := w!"Finset.HasMulAntidiagonal", needs := [0] },  -- K0 + 21
  { name := w!"pretriangulated category", lean := w!"Leanify.Types.PretriangulatedCat", needs := [SegA4.K0 + 3, SegA4.K0 + 6, SegA4.K0 + 9] },  -- K0 + 22
  { name := w!"triangulated category", lean := w!"Leanify.Types.TriangulatedCat", needs := [SegA4.K0 + 3, SegA4.K0 + 6, SegA4.K0 + 9], gives := [K0 + 22] },  -- K0 + 23
  { name := w!"concrete category", lean := w!"Leanify.Types.SmallConcreteCategory", needs := [SegA4.K0 + 3] },  -- K0 + 24
  { name := w!"surjective-injective factorisations", lean := w!"Leanify.Types.SurjInjFactorizationCat", needs := [SegA4.K0 + 3, K0 + 24], prop := true },  -- K0 + 25
  { name := w!"functorial surjective-injective factorisations", lean := w!"Leanify.Types.FunctorialSurjInjFactorizationCat", needs := [SegA4.K0 + 3, K0 + 24], prop := true },  -- K0 + 26
  { name := w!"reflexive quiver", lean := w!"Leanify.Types.ReflQuiverOn", needs := [K0 + 1] },  -- K0 + 27
  { name := w!"free groupoid", lean := w!"IsFreeGroupoid", needs := [SegA4.K0 + 124] },  -- K0 + 28
  { name := w!"totally disconnected groupoid", lean := w!"Leanify.Types.TotallyDisconnectedGroupoid", needs := [SegA4.K0 + 124], prop := true },  -- K0 + 29
  { name := w!"tensor-linear category", lean := w!"CategoryTheory.MonoidalLinear", args := [.par 1], needs := [SegA4.K0 + 3, SegA4.K0 + 6, SegA4.K0 + 146, SegA4.K0 + 7, SegA4.K0 + 38], argNeeds := [142], prop := true },  -- K0 + 30
  { name := w!"ipc property", lean := w!"Leanify.Types.IsIPCOf", needs := [SegA4.K0 + 3, SegA4.K0 + 46, SegA4.K0 + 50], prop := true },  -- K0 + 31
  { name := w!"with conical limits", lean := w!"Leanify.Types.HasConicalLimitsOf", args := [.par 1], needs := [SegA4.K0 + 3, K0 + 16], argNeeds := [SegA4.K0 + 3, SegA4.K0 + 7], prop := true },  -- K0 + 32
  { name := w!"with conical products", lean := w!"Leanify.Types.HasConicalProductsOf", args := [.par 1], needs := [SegA4.K0 + 3, K0 + 16], argNeeds := [SegA4.K0 + 3, SegA4.K0 + 7], prop := true },  -- K0 + 33
  { name := w!"with conical terminal object", lean := w!"Leanify.Types.HasConicalTerminalOf", args := [.par 1], needs := [SegA4.K0 + 3, K0 + 16], argNeeds := [SegA4.K0 + 3, SegA4.K0 + 7], prop := true },  -- K0 + 34
  { name := w!"with conical pullbacks", lean := w!"Leanify.Types.HasConicalPullbacksOf", args := [.par 1], needs := [SegA4.K0 + 3, K0 + 16], argNeeds := [SegA4.K0 + 3, SegA4.K0 + 7], prop := true },  -- K0 + 35
  { name := w!"universally exact category", lean := w!"Leanify.Types.UniversallyExactCat", needs := [SegA4.K0 + 3], prop := true },  -- K0 + 36
  { name := w!"right ore condition", lean := w!"Leanify.Types.RightOreCat", needs := [SegA4.K0 + 3], prop := true },  -- K0 + 37
  { name := w!"sup-finite-compact lattice", lean := w!"Leanify.Types.SupFiniteCompactLattice", needs := [83], prop := true },  -- K0 + 38
  { name := w!"sup-closed-compact lattice", lean := w!"Leanify.Types.SupClosedCompactLattice", needs := [83], prop := true },  -- K0 + 39
  { name := w!"measurable additive action", lean := w!"MeasurableVAdd", args := [.par 1], needs := [85, SegB1.K0 + 54], argNeeds := [167, 85], prop := true },  -- K0 + 40
  { name := w!"jointly measurable additive action", lean := w!"MeasurableVAdd₂", args := [.par 1], needs := [85, SegB1.K0 + 54], argNeeds := [167, 85], prop := true },  -- K0 + 41
  { name := w!"measurable powers", lean := w!"Leanify.Types.MeasurableNatPow", needs := [3, 85], prop := true },  -- K0 + 42
  { name := w!"valuative topology", lean := w!"IsValuativeTopology", needs := [11, SegD3.K0 + 0, 13], prop := true },  -- K0 + 43
  { name := w!"nonarchimedean local field", lean := w!"IsNonarchimedeanLocalField", needs := [12, SegD3.K0 + 0, 13], gives := [K0 + 43, SegD3.K0 + 1, 62], prop := true },  -- K0 + 44
  { name := w!"locally isomorphic algebra", lean := w!"Algebra.IsLocalIso", args := [.par 1], needs := [11, 37], argNeeds := [11], prop := true },  -- K0 + 45
  { name := w!"valued ring", lean := w!"Leanify.Types.ValuedOver", args := [.par 1], needs := [10], argNeeds := [228] },  -- K0 + 46
  { name := w!"bounded scalar multiplication", lean := w!"IsBoundedSMul", args := [.par 1], needs := [197, 7, 35], argNeeds := [199], prop := true },  -- K0 + 47
  { name := w!"unit-power factorization", lean := w!"Leanify.Types.UnitMulPowIrreducibleFactorizationRing", needs := [11], prop := true },  -- K0 + 48
  { name := w!"finitely generated field", lean := w!"Leanify.Types.FieldFGOf", needs := [12], prop := true },  -- K0 + 49
  { name := w!"left-cancellative additive action", lean := w!"IsLeftCancelVAdd", args := [.par 1], needs := [SegB1.K0 + 54], argNeeds := [167], prop := true },  -- K0 + 50
  { name := w!"cancellative additive action", lean := w!"IsCancelVAdd", args := [.par 1], needs := [SegB1.K0 + 54], argNeeds := [167], prop := true },  -- K0 + 51
  { name := w!"semigroup action", lean := w!"SemigroupAction", args := [.par 1], argNeeds := [79] },  -- K0 + 52
  { name := w!"additive semigroup action", lean := w!"AddSemigroupAction", args := [.par 1], argNeeds := [215] },  -- K0 + 53
  { name := w!"action with zero", lean := w!"MulActionWithZero", args := [.par 1], needs := [7], argNeeds := [185] },  -- K0 + 54
  { name := w!"distributive additive action", lean := w!"AddDistribAddAction", args := [.par 1], needs := [167], argNeeds := [167] },  -- K0 + 55
  { name := w!"ordered additive action", lean := w!"IsOrderedVAdd", args := [.par 1], needs := [30, SegB1.K0 + 54], argNeeds := [167, 30], prop := true },  -- K0 + 56
  { name := w!"ordered cancellative action", lean := w!"IsOrderedCancelSMul", args := [.par 1], needs := [30, 178], argNeeds := [4, 30], prop := true },  -- K0 + 57
  { name := w!"ring action", lean := w!"Leanify.Types.RingActionOf", args := [.par 1], needs := [10], argNeeds := [3] },  -- K0 + 58
  { name := w!"incidence", lean := w!"Membership", args := [.par 1] },  -- K0 + 59
  { name := w!"nondegenerate configuration", lean := w!"Configuration.Nondegenerate", args := [.par 1], needs := [K0 + 59], prop := true },  -- K0 + 60
  { name := w!"configuration with intersection points", lean := w!"Configuration.HasPoints", args := [.par 1], needs := [K0 + 59], gives := [K0 + 60] },  -- K0 + 61
  { name := w!"configuration with joining lines", lean := w!"Configuration.HasLines", args := [.par 1], needs := [K0 + 59], gives := [K0 + 60] },  -- K0 + 62
  { name := w!"projective plane", lean := w!"Configuration.ProjectivePlane", args := [.par 1], needs := [K0 + 59], gives := [K0 + 61, K0 + 62] },  -- K0 + 63
  { name := w!"selfadjoint functional calculus", lean := w!"Leanify.Types.SelfAdjointCFC", args := [.real], needs := [10, 93, 13, 37], prop := true },  -- K0 + 64
  { name := w!"isometric selfadjoint functional calculus", lean := w!"Leanify.Types.SelfAdjointIsometricCFC", args := [.real], needs := [10, 93, 15, 37], gives := [K0 + 64], prop := true },  -- K0 + 65
  { name := w!"embedding selfadjoint functional calculus", lean := w!"Leanify.Types.SelfAdjointClosedEmbeddingCFC", args := [.real], needs := [10, 93, 13, 37], gives := [K0 + 64], prop := true },  -- K0 + 66
  { name := w!"unique functional calculus homomorphisms", lean := w!"ContinuousMap.UniqueHom", args := [.real], needs := [10, 93, 13, 37], prop := true },  -- K0 + 67
  { name := w!"selfadjoint nonunital functional calculus", lean := w!"Leanify.Types.SelfAdjointNonUnitalCFC", args := [.real], needs := [SegF3.K0 + 1], prop := true },  -- K0 + 68
  { name := w!"isometric selfadjoint nonunital functional calculus", lean := w!"Leanify.Types.SelfAdjointNonUnitalIsometricCFC", args := [.real], needs := [SegF3.K0 + 1], gives := [K0 + 68], prop := true },  -- K0 + 69
  { name := w!"embedding selfadjoint nonunital functional calculus", lean := w!"Leanify.Types.SelfAdjointNonUnitalClosedEmbeddingCFC", args := [.real], needs := [SegF3.K0 + 1], gives := [K0 + 68], prop := true },  -- K0 + 70
  { name := w!"unique nonunital functional calculus homomorphisms", lean := w!"ContinuousMapZero.UniqueHom", args := [.real], needs := [SegF3.K0 + 1], prop := true },  -- K0 + 71
  { name := w!"opposite group action", lean := w!"Leanify.Types.OpMulAction", args := [.par 1], argNeeds := [4] },  -- K0 + 72
  { name := w!"central scalar action", lean := w!"IsCentralScalar", args := [.par 1], needs := [178, K0 + 72], argNeeds := [4], prop := true },  -- K0 + 73
  { name := w!"opposite additive action", lean := w!"Leanify.Types.OpAddAction", args := [.par 1], argNeeds := [167] },  -- K0 + 74
  { name := w!"central additive action", lean := w!"IsCentralVAdd", args := [.par 1], needs := [SegB1.K0 + 54, K0 + 74], argNeeds := [167], prop := true },  -- K0 + 75
  { name := w!"complex scalar multiplication", lean := w!"Leanify.Types.ComplexModule", needs := [24] },  -- K0 + 76
  { name := w!"hilbert module inner product", lean := w!"CStarModule", args := [.par 1], needs := [24, K0 + 76, 35, 25], argNeeds := [SegF3.K0 + 0, 33] },  -- K0 + 77
  { name := w!"positive power", lean := w!"Leanify.Types.PNatPow" },  -- K0 + 78
  { name := w!"associative positive power", lean := w!"PNatPowAssoc", needs := [0, K0 + 78], prop := true },  -- K0 + 79
  { name := w!"xor", lean := w!"XorOp" },  -- K0 + 80
  { name := w!"lawful xor", lean := w!"LawfulXor", needs := [K0 + 80, 7], prop := true },  -- K0 + 81
  { name := w!"anchor action", lean := w!"Leanify.Types.AnchorAction", args := [.par 1], needs := [96], argNeeds := [11] },  -- K0 + 82
  { name := w!"Lie-Rinehart ring", lean := w!"LieRinehartRing", args := [.par 1], needs := [96, 35, K0 + 82], argNeeds := [11], prop := true },  -- K0 + 83
  { name := w!"reproducing kernel structure", lean := w!"Leanify.Types.RealRKHS", args := [.par 1], needs := [26, 28] }  -- K0 + 84
]
-- «SegA: constants» `(type, TeX name, Lean name, the classes it needs)`
def table1 : List (Ty × Codes × Codes × List Ty) := [
  (P ⟶ P ⟶ .prop, w!"\\operatorname{Reachable}", w!"Leanify.Types.QuiverReachableOf", [cls (K0 + 1)]),  -- C0 + 0
  (P ⟶ .prop, w!"\\operatorname{RootedConnected}", w!"Leanify.Types.RootedConnectedOf", [cls (K0 + 1)]),  -- C0 + 1
  (SP ⟶ P, w!"\\operatorname{root}", w!"Leanify.Types.quiverRootOf", [cls (K0 + 1), cls (K0 + 5)]),  -- C0 + 2
  (.real ⟶ .prop, w!"\\operatorname{PerfectRing}", w!"Leanify.Types.PerfectRingOf", [cls 11]),  -- C0 + 3
  (.real ⟶ .prop, w!"\\operatorname{FermatLastTheoremWith}", w!"Leanify.Types.FLTWithOf", [cls 10]),  -- C0 + 4
  (.real ⟶ .prop, w!"\\operatorname{FermatLastTheoremWith}", w!"Leanify.Types.FLTWith1Of", [cls 11]),  -- C0 + 5
  (PQ ⟶ .prop, w!"\\operatorname{IsAffineMap}", w!"Leanify.Types.ConvAffineMapOf", [clsR (K0 + 8), clsR (K0 + 8) Q]),  -- C0 + 6
  (P ⟶ P ⟶ .real ⟶ P, w!"\\operatorname{convexComb}", w!"Leanify.Types.convexCombOf", [clsR (K0 + 8)]),  -- C0 + 7
  (P ⟶ SP ⟶ .prop, w!"\\operatorname{IsStarConvexSet}", w!"Leanify.Types.ConvStarConvexOf", [clsR (K0 + 8)]),  -- C0 + 8
  (P ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{IsSl2Triple}", w!"Leanify.Types.IsSl2TripleOf", [cls 96]),  -- C0 + 9
  (RP ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{RingQuot}", w!"Leanify.Types.RingQuotRelOf", [cls 10]),  -- C0 + 10
  (RP ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{RingConGen}", w!"Leanify.Types.RingConGenRelOf", [cls 10]),  -- C0 + 11
  (RP ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{ConGen}", w!"Leanify.Types.ConGenRelOf", [cls 0]),  -- C0 + 12
  (RP ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{AddConGen}", w!"Leanify.Types.AddConGenRelOf", [cls 6]),  -- C0 + 13
  (PQ ⟶ P ⟶ P ⟶ Q, w!"\\Delta", w!"Leanify.Types.fwdDiffOf", [cls 169, cls 24 Q]),  -- C0 + 14
  (PQ ⟶ P ⟶ P ⟶ Q, w!"\\tau", w!"Leanify.Types.translateOf", [cls 24]),  -- C0 + 15
  (PQ ⟶ P ⟶ Q, w!"\\operatorname{conjneg}", w!"Leanify.Types.conjnegOf", [cls 168, cls 11 Q, cls 93 Q]),  -- C0 + 16
  (Q ⟶ P ⟶ .real, w!"\\operatorname{per}", w!"Leanify.Types.addPeriodOf", [cls 167 Q, clsOver (SegB1.K0 + 54) Q]),  -- C0 + 17
  (PQ ⟶ .prop, w!"\\operatorname{IsDvdSequence}", w!"Leanify.Types.IsDvdSequenceOf", [cls 3, cls 3 Q]),  -- C0 + 18
  (PQ ⟶ (P ⟶ .par 2) ⟶ .prop, w!"\\operatorname{Similar}", w!"Leanify.Types.SimilarFamOf", [cls 197 Q, cls 197 (.par 2)]),  -- C0 + 19
  (PQ ⟶ (P ⟶ .par 2) ⟶ .prop, w!"\\operatorname{Congruent}", w!"Leanify.Types.CongruentFamOf", [cls 197 Q, cls 197 (.par 2)]),  -- C0 + 20
  ((P ⟶ P) ⟶ .real ⟶ SP, w!"\\operatorname{ptsOfPeriod}", w!"Leanify.Types.ptsOfPeriodOf", []),  -- C0 + 21
  (Q ⟶ SP ⟶ SP, w!"\\operatorname{fixedBy}", w!"Leanify.Types.fixedByOf", [cls 4 Q, clsOver 178 Q]),  -- C0 + 22
  (.real ⟶ .prop, w!"\\operatorname{IsMultiplyPretransitive}", w!"Leanify.Types.MultiplyPretransitiveOf", [cls 4 Q, clsOver 178 Q]),  -- C0 + 23
  ((P ⟶ .real) ⟶ SP ⟶ .real ⟶ .prop, w!"\\operatorname{StrongConcaveOn}", w!"Leanify.Types.StrongConcaveOnOf", [cls 26, clsR 27]),  -- C0 + 24
  (P ⟶ .prop, w!"\\operatorname{MonObj}", w!"Leanify.Types.MonObjOn", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 7)]),  -- C0 + 25
  (P ⟶ .prop, w!"\\operatorname{AddMonObj}", w!"Leanify.Types.AddMonObjOn", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 7)]),  -- C0 + 26
  (P ⟶ .prop, w!"\\operatorname{ComonObj}", w!"Leanify.Types.ComonObjOn", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 7)]),  -- C0 + 27
  (P ⟶ .prop, w!"\\operatorname{GrpObj}", w!"Leanify.Types.GrpObjOn", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 43)]),  -- C0 + 28
  (P ⟶ .prop, w!"\\operatorname{AddGrpObj}", w!"Leanify.Types.AddGrpObjOn", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 43)]),  -- C0 + 29
  (P ⟶ .prop, w!"\\operatorname{BimonObj}", w!"Leanify.Types.BimonObjOn", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 7), cls (SegA4.K0 + 35)]),  -- C0 + 30
  (P ⟶ .prop, w!"\\operatorname{HopfObj}", w!"Leanify.Types.HopfObjOn", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 7), cls (SegA4.K0 + 35)]),  -- C0 + 31
  (P ⟶ .prop, w!"\\operatorname{HasRightDual}", w!"Leanify.Types.HasRightDualOn", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 7)]),  -- C0 + 32
  (P ⟶ .prop, w!"\\operatorname{HasLeftDual}", w!"Leanify.Types.HasLeftDualOn", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 7)]),  -- C0 + 33
  (P ⟶ .prop, w!"\\operatorname{Closed}", w!"Leanify.Types.ClosedOn", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 7)]),  -- C0 + 34
  (P ⟶ .prop, w!"\\operatorname{RingObj}", w!"Leanify.Types.RingObjOn", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 43), cls (SegA4.K0 + 35)]),  -- C0 + 35
  (P ⟶ .prop, w!"\\operatorname{CommRingObj}", w!"Leanify.Types.CommRingObjOn", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 43), cls (SegA4.K0 + 35)]),  -- C0 + 36
  (P ⟶ .prop, w!"\\operatorname{CommGrpObj}", w!"Leanify.Types.CommGrpObjOn", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 43), cls (SegA4.K0 + 35)]),  -- C0 + 37
  (P ⟶ P ⟶ .prop, w!"\\operatorname{ExactPairing}", w!"Leanify.Types.ExactPairingOn", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 7)]),  -- C0 + 38
  (P ⟶ P ⟶ .prop, w!"\\operatorname{OverClass}", w!"Leanify.Types.OverClassOn", [cls (SegA4.K0 + 3)]),  -- C0 + 39
  ((P ⟶ SQ) ⟶ .prop, w!"\\operatorname{GradedMonoid}", w!"Leanify.Types.GradedMonoidFam", [cls 167, cls 10 Q]),  -- C0 + 40
  ((P ⟶ SQ) ⟶ .prop, w!"\\operatorname{GradedOne}", w!"Leanify.Types.GradedOneFam", [cls 167, cls 10 Q]),  -- C0 + 41
  ((P ⟶ SQ) ⟶ .prop, w!"\\operatorname{GradedMul}", w!"Leanify.Types.GradedMulFam", [cls 167, cls 10 Q]),  -- C0 + 42
  ((P ⟶ SQ) ⟶ .prop, w!"\\operatorname{GradedRing}", w!"Leanify.Types.GradedRingFam", [cls 167, cls 10 Q]),  -- C0 + 43
  ((P ⟶ SQ) ⟶ .prop, w!"\\operatorname{Decomposition}", w!"Leanify.Types.DecompositionFam", [cls 24 Q]),  -- C0 + 44
  ((P ⟶ SQ) ⟶ Q ⟶ .prop, w!"\\operatorname{IsHomogeneousElem}", w!"Leanify.Types.HomogeneousElemFam", [cls 10 Q]),  -- C0 + 45
  (PQ ⟶ (P ⟶ SQ) ⟶ SP ⟶ .prop, w!"\\operatorname{pi}", w!"Leanify.Types.InSetPiOf", []),  -- C0 + 46
  (PQ ⟶ PQ ⟶ .prop, w!"\\operatorname{StrongLT}", w!"Leanify.Types.StrongLTOf", [cls 31 Q]),  -- C0 + 47
  (SP ⟶ RP, w!"\\operatorname{offDiag}", w!"Leanify.Types.offDiagRelOf", []),  -- C0 + 48
  (P ⟶ RP ⟶ SP, w!"\\operatorname{ball}", w!"Leanify.Types.entourageBallOf", []),  -- C0 + 49
  (RP ⟶ .prop, w!"\\operatorname{IsCornerFree}", w!"Leanify.Types.CornerFreeRelOf", [cls 169]),  -- C0 + 50
  (SP ⟶ SP ⟶ P ⟶ RP, w!"\\operatorname{antidiag}", w!"Leanify.Types.mulAntidiagRelOf", [cls 0]),  -- C0 + 51
  (SP ⟶ SP ⟶ P ⟶ RP, w!"\\operatorname{antidiag}", w!"Leanify.Types.addAntidiagRelOf", [cls 6]),  -- C0 + 52
  ((P ⟶ SQ) ⟶ .prop, w!"\\operatorname{LeftTotal}", w!"Leanify.Types.LeftTotalRelOf", []),  -- C0 + 53
  ((P ⟶ SQ) ⟶ .prop, w!"\\operatorname{RightTotal}", w!"Leanify.Types.RightTotalRelOf", []),  -- C0 + 54
  ((P ⟶ SQ) ⟶ .prop, w!"\\operatorname{BiTotal}", w!"Leanify.Types.BiTotalRelOf", []),  -- C0 + 55
  ((P ⟶ SQ) ⟶ .prop, w!"\\operatorname{LeftUnique}", w!"Leanify.Types.LeftUniqueRelOf", []),  -- C0 + 56
  ((P ⟶ SQ) ⟶ .prop, w!"\\operatorname{RightUnique}", w!"Leanify.Types.RightUniqueRelOf", []),  -- C0 + 57
  ((P ⟶ SQ) ⟶ .prop, w!"\\operatorname{BiUnique}", w!"Leanify.Types.BiUniqueRelOf", []),  -- C0 + 58
  ((P ⟶ SQ) ⟶ SP ⟶ SQ, w!"\\operatorname{upperPolar}", w!"Leanify.Types.upperPolarOf", []),  -- C0 + 59
  ((P ⟶ SQ) ⟶ SQ ⟶ SP, w!"\\operatorname{lowerPolar}", w!"Leanify.Types.lowerPolarOf", []),  -- C0 + 60
  ((P ⟶ SQ) ⟶ SP ⟶ .prop, w!"\\operatorname{IsExtent}", w!"Leanify.Types.IsExtentOf", []),  -- C0 + 61
  ((P ⟶ SQ) ⟶ SQ ⟶ .prop, w!"\\operatorname{IsIntent}", w!"Leanify.Types.IsIntentOf", []),  -- C0 + 62
  ((P ⟶ SQ) ⟶ .prop, w!"\\operatorname{Semicontinuous}", w!"Leanify.Types.SemicontRelOf", [cls 13]),  -- C0 + 63
  ((P ⟶ SQ) ⟶ P ⟶ .prop, w!"\\operatorname{SemicontinuousAt}", w!"Leanify.Types.SemicontRelAtOf", [cls 13]),  -- C0 + 64
  ((P ⟶ SQ) ⟶ SP ⟶ .prop, w!"\\operatorname{SemicontinuousOn}", w!"Leanify.Types.SemicontRelOnOf", [cls 13]),  -- C0 + 65
  ((P ⟶ SQ) ⟶ SP ⟶ P ⟶ .prop, w!"\\operatorname{SemicontinuousWithinAt}", w!"Leanify.Types.SemicontRelWithinAtOf", [cls 13]),  -- C0 + 66
  ((P ⟶ P) ⟶ (P ⟶ P) ⟶ .prop, w!"\\operatorname{Commute}", w!"Leanify.Types.FunCommute2Of", []),  -- C0 + 67
  ((P ⟶ P) ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{SameCycle}", w!"Leanify.Types.SameCycleOf", []),  -- C0 + 68
  ((P ⟶ P) ⟶ (P ⟶ P) ⟶ .prop, w!"\\operatorname{Disjoint}", w!"Leanify.Types.PermDisjointOf", []),  -- C0 + 69
  ((P ⟶ P) ⟶ SP ⟶ .prop, w!"\\operatorname{IsCycleOn}", w!"Leanify.Types.IsCycleOnOf", []),  -- C0 + 70
  ((P ⟶ P) ⟶ .prop, w!"\\operatorname{IsThreeCycle}", w!"Leanify.Types.IsThreeCycleOf", [cls 21]),  -- C0 + 71
  ((P ⟶ P) ⟶ SP, w!"\\operatorname{supp}", w!"Leanify.Types.permSupportOf", [cls 21]),  -- C0 + 72
  ((P ⟶ (Q ⟶ .par 2)) ⟶ .prop, w!"\\operatorname{Equicontinuous}", w!"Leanify.Types.EquicontFamOf", [cls 13 Q, cls 144 (.par 2)]),  -- C0 + 73
  ((P ⟶ (Q ⟶ .par 2)) ⟶ Q ⟶ .prop, w!"\\operatorname{EquicontinuousAt}", w!"Leanify.Types.EquicontAtFamOf", [cls 13 Q, cls 144 (.par 2)]),  -- C0 + 74
  ((P ⟶ (Q ⟶ .par 2)) ⟶ SQ ⟶ .prop, w!"\\operatorname{EquicontinuousOn}", w!"Leanify.Types.EquicontOnFamOf", [cls 13 Q, cls 144 (.par 2)]),  -- C0 + 75
  ((P ⟶ (Q ⟶ .par 2)) ⟶ SQ ⟶ Q ⟶ .prop, w!"\\operatorname{EquicontinuousWithinAt}", w!"Leanify.Types.EquicontWithinAtFamOf", [cls 13 Q, cls 144 (.par 2)]),  -- C0 + 76
  ((P ⟶ (Q ⟶ .par 2)) ⟶ .prop, w!"\\operatorname{UniformEquicontinuous}", w!"Leanify.Types.UnifEquicontFamOf", [cls 144 Q, cls 144 (.par 2)]),  -- C0 + 77
  ((P ⟶ (Q ⟶ .par 2)) ⟶ SQ ⟶ .prop, w!"\\operatorname{UniformEquicontinuousOn}", w!"Leanify.Types.UnifEquicontOnFamOf", [cls 144 Q, cls 144 (.par 2)]),  -- C0 + 78
  ((P ⟶ (Q ⟶ .par 2)) ⟶ (Q ⟶ .par 2) ⟶ SQ ⟶ .prop, w!"\\operatorname{HasSumUniformlyOn}", w!"Leanify.Types.HasSumUniformlyOnFamOf", [cls 169 (.par 2), cls 144 (.par 2)]),  -- C0 + 79
  ((P ⟶ (Q ⟶ .par 2)) ⟶ (Q ⟶ .par 2) ⟶ .prop, w!"\\operatorname{HasSumUniformly}", w!"Leanify.Types.HasSumUniformlyFamOf", [cls 169 (.par 2), cls 144 (.par 2)]),  -- C0 + 80
  ((P ⟶ (Q ⟶ .par 2)) ⟶ SQ ⟶ .prop, w!"\\operatorname{SummableUniformlyOn}", w!"Leanify.Types.SummableUniformlyOnFamOf", [cls 169 (.par 2), cls 144 (.par 2)]),  -- C0 + 81
  ((P ⟶ (Q ⟶ .par 2)) ⟶ (Q ⟶ .par 2) ⟶ SQ ⟶ .prop, w!"\\operatorname{HasSumLocallyUniformlyOn}", w!"Leanify.Types.HasSumLocallyUniformlyOnFamOf", [cls 13 Q, cls 169 (.par 2), cls 144 (.par 2)]),  -- C0 + 82
  ((P ⟶ (Q ⟶ .par 2)) ⟶ (Q ⟶ .par 2) ⟶ .prop, w!"\\operatorname{HasSumLocallyUniformly}", w!"Leanify.Types.HasSumLocallyUniformlyFamOf", [cls 13 Q, cls 169 (.par 2), cls 144 (.par 2)]),  -- C0 + 83
  ((P ⟶ (Q ⟶ .par 2)) ⟶ SQ ⟶ .prop, w!"\\operatorname{SummableLocallyUniformlyOn}", w!"Leanify.Types.SummableLocallyUniformlyOnFamOf", [cls 13 Q, cls 169 (.par 2), cls 144 (.par 2)]),  -- C0 + 84
  ((P ⟶ (Q ⟶ .par 2)) ⟶ (Q ⟶ .par 2) ⟶ SQ ⟶ .prop, w!"\\operatorname{HasProdUniformlyOn}", w!"Leanify.Types.HasProdUniformlyOnFamOf", [cls 11 (.par 2), cls 144 (.par 2)]),  -- C0 + 85
  ((P ⟶ (Q ⟶ .par 2)) ⟶ (Q ⟶ .par 2) ⟶ .prop, w!"\\operatorname{HasProdUniformly}", w!"Leanify.Types.HasProdUniformlyFamOf", [cls 11 (.par 2), cls 144 (.par 2)]),  -- C0 + 86
  ((P ⟶ (Q ⟶ .par 2)) ⟶ SQ ⟶ .prop, w!"\\operatorname{MultipliableUniformlyOn}", w!"Leanify.Types.MultipliableUniformlyOnFamOf", [cls 11 (.par 2), cls 144 (.par 2)]),  -- C0 + 87
  ((P ⟶ (Q ⟶ .par 2)) ⟶ (Q ⟶ .par 2) ⟶ SQ ⟶ .prop, w!"\\operatorname{HasProdLocallyUniformlyOn}", w!"Leanify.Types.HasProdLocallyUniformlyOnFamOf", [cls 13 Q, cls 11 (.par 2), cls 144 (.par 2)]),  -- C0 + 88
  ((P ⟶ (Q ⟶ .par 2)) ⟶ (Q ⟶ .par 2) ⟶ .prop, w!"\\operatorname{HasProdLocallyUniformly}", w!"Leanify.Types.HasProdLocallyUniformlyFamOf", [cls 13 Q, cls 11 (.par 2), cls 144 (.par 2)]),  -- C0 + 89
  ((P ⟶ (Q ⟶ .par 2)) ⟶ SQ ⟶ .prop, w!"\\operatorname{MultipliableLocallyUniformlyOn}", w!"Leanify.Types.MultipliableLocallyUniformlyOnFamOf", [cls 13 Q, cls 11 (.par 2), cls 144 (.par 2)]),  -- C0 + 90
  (PQ ⟶ .prop, w!"\\operatorname{Primrec}", w!"Leanify.Types.PrimrecMapOf", [cls (K0 + 17), cls (K0 + 17) Q]),  -- C0 + 91
  (PQ ⟶ .prop, w!"\\operatorname{Computable}", w!"Leanify.Types.ComputableMapOf", [cls (K0 + 17), cls (K0 + 17) Q]),  -- C0 + 92
  (SP ⟶ .prop, w!"\\operatorname{PrimrecPred}", w!"Leanify.Types.PrimrecPredSetOf", [cls (K0 + 17)]),  -- C0 + 93
  (SP ⟶ .prop, w!"\\operatorname{ComputablePred}", w!"Leanify.Types.ComputablePredSetOf", [cls (K0 + 17)]),  -- C0 + 94
  ((P ⟶ (Q ⟶ .par 2)) ⟶ .prop, w!"\\operatorname{Primrec₂}", w!"Leanify.Types.Primrec2FamOf", [cls (K0 + 17), cls (K0 + 17) Q, cls (K0 + 17) (.par 2)]),  -- C0 + 95
  ((P ⟶ (Q ⟶ .par 2)) ⟶ .prop, w!"\\operatorname{Computable₂}", w!"Leanify.Types.Computable2FamOf", [cls (K0 + 17), cls (K0 + 17) Q, cls (K0 + 17) (.par 2)]),  -- C0 + 96
  ((P ⟶ SQ) ⟶ .prop, w!"\\operatorname{PrimrecRel}", w!"Leanify.Types.PrimrecRelOf", [cls (K0 + 17), cls (K0 + 17) Q]),  -- C0 + 97
  ((P ⟶ (Q ⟶ .par 2)) ⟶ .prop, w!"\\operatorname{Injective2}", w!"Leanify.Types.Injective2FamOf", []),  -- C0 + 98
  ((P ⟶ (Q ⟶ .par 2)) ⟶ SP ⟶ SQ ⟶ (.par 2 ⟶ .prop), w!"\\operatorname{image2}", w!"Leanify.Types.image2FamOf", [])  -- C0 + 99
]
def table2 : List (Ty × Codes × Codes × List Ty) := [
  ((P ⟶ (Q ⟶ .par 2)) ⟶ .prop, w!"\\operatorname{UniformContinuous₂}", w!"Leanify.Types.UniformContinuous2FamOf", [cls 144, cls 144 Q, cls 144 (.par 2)]),  -- C0 + 100
  (PQ ⟶ (Q ⟶ .par 2) ⟶ .prop, w!"\\operatorname{Exact}", w!"Leanify.Types.ExactPairOf", [cls 7 (.par 2)]),  -- C0 + 101
  (PQ ⟶ (Q ⟶ .par 2) ⟶ .prop, w!"\\operatorname{MulExact}", w!"Leanify.Types.MulExactPairOf", [cls 1 (.par 2)]),  -- C0 + 102
  ((P ⟶ .real) ⟶ .real ⟶ P ⟶ .real, w!"\\operatorname{truncation}", w!"Leanify.Types.truncationOf", []),  -- C0 + 103
  (SP ⟶ SP ⟶ .real, w!"\\operatorname{index}", w!"Leanify.Types.haarIndexOf", [cls 4]),  -- C0 + 104
  (SP ⟶ SP ⟶ .real, w!"\\operatorname{index}", w!"Leanify.Types.haarAddIndexOf", [cls 168]),  -- C0 + 105
  ((SP ⟶ .prop) ⟶ (SP ⟶ .prop), w!"\\operatorname{shadow}", w!"Leanify.Types.shadowOf", [cls 21]),  -- C0 + 106
  ((SP ⟶ .prop) ⟶ (SP ⟶ .prop), w!"\\operatorname{upShadow}", w!"Leanify.Types.upShadowOf", [cls 21]),  -- C0 + 107
  ((SP ⟶ .prop) ⟶ (SP ⟶ .prop), w!"\\operatorname{shatterer}", w!"Leanify.Types.shattererOf", [cls 21]),  -- C0 + 108
  ((SP ⟶ .prop) ⟶ .real ⟶ (SP ⟶ .prop), w!"\\operatorname{slice}", w!"Leanify.Types.sliceOf", [cls 21]),  -- C0 + 109
  ((SP ⟶ .prop) ⟶ P ⟶ (SP ⟶ .prop), w!"\\operatorname{memberSubfamily}", w!"Leanify.Types.memberSubfamilyOf", [cls 21]),  -- C0 + 110
  ((SP ⟶ .prop) ⟶ P ⟶ (SP ⟶ .prop), w!"\\operatorname{nonMemberSubfamily}", w!"Leanify.Types.nonMemberSubfamilyOf", [cls 21]),  -- C0 + 111
  ((SP ⟶ .prop) ⟶ SP ⟶ .prop, w!"\\operatorname{Shatters}", w!"Leanify.Types.ShattersOf", [cls 21]),  -- C0 + 112
  (.real ⟶ SP ⟶ (SP ⟶ .prop), w!"\\operatorname{powersetCard}", w!"Leanify.Types.powersetCardOf", []),  -- C0 + 113
  (PQ ⟶ (P ⟶ .real) ⟶ SP ⟶ Q, w!"\\operatorname{centerMass}", w!"Leanify.Types.centerMassOf", [cls 26 Q, clsR 27 Q]),  -- C0 + 114
  (PQ ⟶ SP ⟶ cls 180 Q, w!"\\operatorname{nodal}", w!"Leanify.Types.nodalOf", [cls 11 Q]),  -- C0 + 115
  (GR ⟶ SP ⟶ SP ⟶ .real, w!"\\operatorname{edgeDensity}", w!"Leanify.Types.edgeDensityOf", []),  -- C0 + 116
  (SP ⟶ P, w!"\\operatorname{some}", w!"Leanify.Types.someOfSet", [cls 20]),  -- C0 + 117
  (SP ⟶ P, w!"\\operatorname{min}", w!"Leanify.Types.wfMinOf", [cls 32, cls 20]),  -- C0 + 118
  (Q ⟶ PQ ⟶ P, w!"\\operatorname{surjInv}", w!"Leanify.Types.surjInvOf", [cls 20]),  -- C0 + 119
  (PQ ⟶ SP ⟶ P, w!"\\operatorname{argminOn}", w!"Leanify.Types.argminOnOf", [cls 20, cls 31 Q, cls 141 Q]),  -- C0 + 120
  ((P ⟶ P) ⟶ P, w!"\\operatorname{fixedPoint}", w!"Leanify.Types.contractionFixedPointOf", [cls 15, cls 29, cls 20]),  -- C0 + 121
  (PQ ⟶ SQ, w!"\\operatorname{parallelepiped}", w!"Leanify.Types.parallelepipedOf", [cls 21, cls 26 Q, clsR 27 Q]),  -- C0 + 122
  ((P ⟶ .real) ⟶ P ⟶ .real, w!"\\operatorname{seminormFromBounded}", w!"Leanify.Types.seminormFromBoundedOf", [cls 11]),  -- C0 + 123
  (PQ ⟶ .real, w!"\\operatorname{hammingNorm}", w!"Leanify.Types.hammingNormOf", [cls 21, cls 7 Q]),  -- C0 + 124
  ((PQ ⟶ .prop) ⟶ .prop, w!"\\operatorname{Equicontinuous}", w!"Leanify.Types.SetEquicontinuousOf", [cls 13, cls 144 Q]),  -- C0 + 125
  ((PQ ⟶ .prop) ⟶ P ⟶ .prop, w!"\\operatorname{EquicontinuousAt}", w!"Leanify.Types.SetEquicontinuousAtOf", [cls 13, cls 144 Q]),  -- C0 + 126
  ((PQ ⟶ .prop) ⟶ SP ⟶ .prop, w!"\\operatorname{EquicontinuousOn}", w!"Leanify.Types.SetEquicontinuousOnOf", [cls 13, cls 144 Q]),  -- C0 + 127
  ((PQ ⟶ .prop) ⟶ P ⟶ SP ⟶ .prop, w!"\\operatorname{EquicontinuousWithinAt}", w!"Leanify.Types.SetEquicontinuousWithinAtOf", [cls 13, cls 144 Q]),  -- C0 + 128
  ((PQ ⟶ .prop) ⟶ .prop, w!"\\operatorname{UniformEquicontinuous}", w!"Leanify.Types.SetUniformEquicontinuousOf", [cls 144, cls 144 Q]),  -- C0 + 129
  ((PQ ⟶ .prop) ⟶ SP ⟶ .prop, w!"\\operatorname{UniformEquicontinuousOn}", w!"Leanify.Types.SetUniformEquicontinuousOnOf", [cls 144, cls 144 Q]),  -- C0 + 130
  ((PQ ⟶ .prop) ⟶ .prop, w!"\\operatorname{SeparatesPoints}", w!"Leanify.Types.SetSeparatesPointsOf", []),  -- C0 + 131
  ((PQ ⟶ .prop) ⟶ SP ⟶ SQ, w!"\\operatorname{seq}", w!"Leanify.Types.setSeqOf", []),  -- C0 + 132
  ((SP ⟶ .prop) ⟶ .prop, w!"\\operatorname{IsBlockSystem}", w!"Leanify.Types.IsBlockSystemOf", [cls 4 Q, clsOver 178 Q]),  -- C0 + 133
  ((SP ⟶ .prop) ⟶ SP ⟶ .prop, w!"\\operatorname{HasCountableSeparatingOn}", w!"Leanify.Types.HasCountableSeparatingOnOf", []),  -- C0 + 134
  ((SP ⟶ .prop) ⟶ PQ ⟶ .prop, w!"\\operatorname{ScottContinuousOn}", w!"Leanify.Types.ScottContinuousOnOf", [cls 32, cls 32 Q]),  -- C0 + 135
  (.real ⟶ GR ⟶ (SP ⟶ .prop), w!"\\operatorname{cliqueSet}", w!"Leanify.Types.cliqueSetOf", []),  -- C0 + 136
  (.real ⟶ GR ⟶ (SP ⟶ .prop), w!"\\operatorname{indepSetSet}", w!"Leanify.Types.indepSetSetOf", []),  -- C0 + 137
  ((.real ⟶ P) ⟶ .prop, w!"\\operatorname{IsEllipticSequence}", w!"Leanify.Types.IsEllipticSequenceOf", [cls 11]),  -- C0 + 138
  ((.real ⟶ P) ⟶ .prop, w!"\\operatorname{IsEllipticDvdSequence}", w!"Leanify.Types.IsEllipticDvdSequenceOf", [cls 11]),  -- C0 + 139
  (P ⟶ P ⟶ P ⟶ .real ⟶ P, w!"\\operatorname{normEDS}", w!"Leanify.Types.normEDSOf", [cls 11]),  -- C0 + 140
  (P ⟶ P ⟶ P ⟶ .real ⟶ P, w!"\\operatorname{preNormEDS}", w!"Leanify.Types.preNormEDSOf", [cls 11]),  -- C0 + 141
  (SP ⟶ SP, w!"\\operatorname{fundamentalInterior}", w!"Leanify.Types.fundamentalInteriorOf", [cls 4 Q, clsOver 178 Q]),  -- C0 + 142
  (SP ⟶ SP, w!"\\operatorname{fundamentalFrontier}", w!"Leanify.Types.fundamentalFrontierOf", [cls 4 Q, clsOver 178 Q]),  -- C0 + 143
  (SP ⟶ SP, w!"\\operatorname{addFundamentalInterior}", w!"Leanify.Types.addFundamentalInteriorOf", [cls 168 Q, clsOver (SegB1.K0 + 54) Q]),  -- C0 + 144
  (SP ⟶ SP, w!"\\operatorname{addFundamentalFrontier}", w!"Leanify.Types.addFundamentalFrontierOf", [cls 168 Q, clsOver (SegB1.K0 + 54) Q]),  -- C0 + 145
  (.real ⟶ (P ⟶ .real) ⟶ P ⟶ .real, w!"\\operatorname{unitPartition.index}", w!"Leanify.Types.unitPartitionIndexOf", []),  -- C0 + 146
  (.real ⟶ (P ⟶ .real) ⟶ P ⟶ .real, w!"\\operatorname{unitPartition.tag}", w!"Leanify.Types.unitPartitionTagOf", []),  -- C0 + 147
  ((P ⟶ (Q ⟶ .par 2)) ⟶ (Q ⟶ .par 2) ⟶ .real ⟶ P ⟶ SQ, w!"\\operatorname{notConvergentSeq}", w!"Leanify.Types.notConvergentSeqFamOf", [cls 32, cls 196 (.par 2)]),  -- C0 + 148
  (PQ ⟶ P ⟶ Q, w!"\\operatorname{AEMeasurable.mk}", w!"Leanify.Types.aemeasurableMkOf", [cls (SegA4.K0 + 0), cls 85 Q]),  -- C0 + 149
  (PQ ⟶ P ⟶ Q, w!"\\operatorname{AEStronglyMeasurable.mk}", w!"Leanify.Types.aestronglyMeasurableMkOf", [cls (SegA4.K0 + 0), cls 13 Q]),  -- C0 + 150
  (PQ ⟶ P ⟶ Q, w!"\\operatorname{AEFinStronglyMeasurable.mk}", w!"Leanify.Types.aefinStronglyMeasurableMkOf", [cls (SegA4.K0 + 0), cls 13 Q, cls 7 Q]),  -- C0 + 151
  (cls (K0 + 19) ⟶ cls (K0 + 19) ⟶ SP, w!"\\operatorname{nullSet}", w!"Leanify.Types.singularNullSetOf", [cls 85]),  -- C0 + 152
  (PQ ⟶ cls (K0 + 19) ⟶ P ⟶ Q, w!"\\operatorname{AEMeasurable.mk}", w!"Leanify.Types.aemeasurableMkUnderOf", [cls 85, cls 85 Q]),  -- C0 + 153
  (PQ ⟶ cls (K0 + 19) ⟶ P ⟶ Q, w!"\\operatorname{AEStronglyMeasurable.mk}", w!"Leanify.Types.aestronglyMeasurableMkUnderOf", [cls 85, cls 13 Q]),  -- C0 + 154
  (PQ ⟶ cls (K0 + 19) ⟶ P ⟶ Q, w!"\\operatorname{AEFinStronglyMeasurable.mk}", w!"Leanify.Types.aefinStronglyMeasurableMkUnderOf", [cls 85, cls 13 Q, cls 7 Q]),  -- C0 + 155
  (RP ⟶ SP ⟶ P, w!"\\operatorname{min}", w!"Leanify.Types.wfRelMinOf", [cls 20]),  -- C0 + 156
  (RP ⟶ SP ⟶ P, w!"\\operatorname{sup}", w!"Leanify.Types.wfRelSupOf", [cls 20]),  -- C0 + 157
  (SP ⟶ P, w!"\\operatorname{min}", w!"Leanify.Types.wfLTMinOf", [cls 31, cls 141, cls 20]),  -- C0 + 158
  (SP ⟶ P, w!"\\operatorname{max}", w!"Leanify.Types.wfGTMaxOf", [cls 31, cls (SegA1.K0 + 32), cls 20]),  -- C0 + 159
  (PQ ⟶ SP ⟶ P, w!"\\operatorname{argmaxOn}", w!"Leanify.Types.argmaxOnOf", [cls 20, cls 31 Q, cls (SegA1.K0 + 32) Q]),  -- C0 + 160
  (SP ⟶ P ⟶ .real ⟶ P, w!"\\operatorname{enumerateCountable}", w!"Leanify.Types.enumerateCountableOf", []),  -- C0 + 161
  (SP ⟶ P, w!"\\operatorname{choose}", w!"Leanify.Types.uniqueMemberOf", [cls 21, cls 20]),  -- C0 + 162
  (SP ⟶ .prop, w!"\\operatorname{Nontrivial}", w!"Leanify.Types.FinsetNontrivialOf", []),  -- C0 + 163
  ((P ⟶ .real) ⟶ SP ⟶ .real, w!"\\operatorname{expect}", w!"Leanify.Types.expectOf", []),  -- C0 + 164
  (SP ⟶ SP ⟶ SP, w!"\\operatorname{diffs}", w!"Leanify.Types.diffsOf", [cls 219]),  -- C0 + 165
  (SP ⟶ SP ⟶ SP, w!"\\operatorname{disjSups}", w!"Leanify.Types.disjSupsOf", [cls 219]),  -- C0 + 166
  (SP ⟶ SP, w!"\\operatorname{compls}", w!"Leanify.Types.complsOf", [cls 84]),  -- C0 + 167
  (SP ⟶ P ⟶ P, w!"\\operatorname{truncatedSup}", w!"Leanify.Types.truncatedSupOf", [cls 81, cls 195]),  -- C0 + 168
  (SP ⟶ P ⟶ P, w!"\\operatorname{truncatedInf}", w!"Leanify.Types.truncatedInfOf", [cls 81, cls 195]),  -- C0 + 169
  (P ⟶ P ⟶ SP ⟶ SP, w!"\\operatorname{compression}", w!"Leanify.Types.uvCompressionOf", [cls 219]),  -- C0 + 170
  (P ⟶ P ⟶ SP ⟶ .prop, w!"\\operatorname{IsCompressed}", w!"Leanify.Types.IsUVCompressedOf", [cls 219]),  -- C0 + 171
  (P ⟶ (SP ⟶ .prop) ⟶ (SP ⟶ .prop), w!"\\operatorname{compression}", w!"Leanify.Types.downCompressionOf", [cls 21]),  -- C0 + 172
  ((SP ⟶ .prop) ⟶ .real ⟶ (SP ⟶ .prop), w!"\\operatorname{falling}", w!"Leanify.Types.fallingOf", [cls 21]),  -- C0 + 173
  ((SP ⟶ .prop) ⟶ .real ⟶ .prop, w!"\\operatorname{IsInitSeg}", w!"Leanify.Types.IsColexInitSegOf", [cls 34, cls 21]),  -- C0 + 174
  (SP ⟶ (SP ⟶ .prop), w!"\\operatorname{initSeg}", w!"Leanify.Types.colexInitSegOf", [cls 34, cls 21]),  -- C0 + 175
  ((SP ⟶ .prop) ⟶ .real, w!"\\operatorname{vcDim}", w!"Leanify.Types.vcDimOf", [cls 21]),  -- C0 + 176
  ((SP ⟶ .prop) ⟶ .real, w!"\\operatorname{supSum}", w!"Leanify.Types.azSupSumOf", [cls 21]),  -- C0 + 177
  ((SP ⟶ .prop) ⟶ .real, w!"\\operatorname{infSum}", w!"Leanify.Types.azInfSumOf", [cls 21]),  -- C0 + 178
  (SP ⟶ (SP ⟶ .prop), w!"\\operatorname{ssubsets}", w!"Leanify.Types.ssubsetsOf", []),  -- C0 + 179
  (GR ⟶ SP ⟶ SP ⟶ RP, w!"\\operatorname{interedges}", w!"Leanify.Types.interedgesRelOf", []),  -- C0 + 180
  (GR ⟶ .real ⟶ SP ⟶ SP ⟶ .prop, w!"\\operatorname{IsUniform}", w!"Leanify.Types.IsUniformGraphOf", []),  -- C0 + 181
  (GR ⟶ .real ⟶ SP ⟶ SP ⟶ SP, w!"\\operatorname{nonuniformWitness}", w!"Leanify.Types.nonuniformWitnessOf", []),  -- C0 + 182
  ((P ⟶ SQ) ⟶ SP ⟶ SQ ⟶ (P ⟶ SQ), w!"\\operatorname{interedges}", w!"Leanify.Types.relInteredgesOf", []),  -- C0 + 183
  ((P ⟶ SQ) ⟶ SP ⟶ SQ ⟶ .real, w!"\\operatorname{edgeDensity}", w!"Leanify.Types.relEdgeDensityOf", []),  -- C0 + 184
  ((P ⟶ SQ) ⟶ SP ⟶ Q ⟶ SP, w!"\\operatorname{bipartiteBelow}", w!"Leanify.Types.bipartiteBelowOf", []),  -- C0 + 185
  ((P ⟶ SQ) ⟶ SQ ⟶ P ⟶ SQ, w!"\\operatorname{bipartiteAbove}", w!"Leanify.Types.bipartiteAboveOf", []),  -- C0 + 186
  (SP ⟶ RP, w!"\\operatorname{diag}", w!"Leanify.Types.finsetDiagRelOf", []),  -- C0 + 187
  (PQ ⟶ SP ⟶ Q, w!"\\operatorname{centroid}", w!"Leanify.Types.centroidOf", [cls 26 Q, clsR 27 Q]),  -- C0 + 188
  (PQ ⟶ SP ⟶ P ⟶ cls 180 Q, w!"\\operatorname{basis}", w!"Leanify.Types.lagrangeBasisOf", [cls 12 Q]),  -- C0 + 189
  (PQ ⟶ SP ⟶ P ⟶ Q, w!"\\operatorname{nodalWeight}", w!"Leanify.Types.nodalWeightOf", [cls 12 Q]),  -- C0 + 190
  ((P ⟶ P) ⟶ SP ⟶ SQ ⟶ .prop, w!"\\operatorname{IsDecompOn}", w!"Leanify.Types.IsDecompOnOf", [cls 4 Q, clsOver 178 Q]),  -- C0 + 191
  (PQ ⟶ .prop, w!"\\operatorname{NonTorsionWeight}", w!"Leanify.Types.NonTorsionWeightOf", [cls 10 (.par 2), cls 24 Q, clsOver 35 (.par 2) Q]),  -- C0 + 192
  (P ⟶ RP, w!"\\operatorname{antidiagonal}", w!"Leanify.Types.antidiagRelOf", [cls 6, cls (K0 + 20)]),  -- C0 + 193
  (P ⟶ RP, w!"\\operatorname{mulAntidiagonal}", w!"Leanify.Types.mulAntidiagFinRelOf", [cls 0, cls (K0 + 21)]),  -- C0 + 194
  (PQ ⟶ P ⟶ P ⟶ Q, w!"\\operatorname{slope}", w!"Leanify.Types.slopeOf", [cls 12, cls 24 Q, clsOver 35 P Q]),  -- C0 + 195
  (SP ⟶ .prop, w!"\\operatorname{Collinear}", w!"Leanify.Types.CollinearOf", [cls 26, clsR 27]),  -- C0 + 196
  (SP ⟶ .prop, w!"\\operatorname{Coplanar}", w!"Leanify.Types.CoplanarOf", [cls 26, clsR 27]),  -- C0 + 197
  (SP ⟶ SP, w!"\\operatorname{spanPoints}", w!"Leanify.Types.spanPointsOf", [cls 26, clsR 27]),  -- C0 + 198
  (SP ⟶ SP, w!"\\operatorname{asymptoticCone}", w!"Leanify.Types.asymptoticConeOf", [cls 26, clsR 27])  -- C0 + 199
]
def table3 : List (Ty × Codes × Codes × List Ty) := [
  (.prop, w!"\\operatorname{IsIntegralClosure}", w!"Leanify.Types.IsIntegralClosureOf", [cls 11 (.par 2), cls 11 Q, cls 11, clsOver 37 Q, clsOver 37 (.par 2)]),  -- C0 + 200
  (.prop, w!"\\operatorname{IsNormalClosure}", w!"Leanify.Types.IsNormalClosureOf", [cls 12 (.par 2), cls 12 Q, clsOver 37 (.par 2) Q, cls 12, clsOver 37 (.par 2)]),  -- C0 + 201
  (.prop, w!"\\operatorname{VAddCommClass}", w!"Leanify.Types.VAddCommClassOf", [cls 167 (.par 2), cls 167 Q, clsOver (SegB1.K0 + 54) Q, clsOver (SegB1.K0 + 54) (.par 2)]),  -- C0 + 202
  (.prop, w!"\\operatorname{VAddAssocClass}", w!"Leanify.Types.VAddAssocClassOf", [cls 167 (.par 2), cls 167 Q, clsOver (SegB1.K0 + 54) (.par 2) Q, clsOver (SegB1.K0 + 54) Q, clsOver (SegB1.K0 + 54) (.par 2)]),  -- C0 + 203
  ((P ⟶ .par 2) ⟶ PQ ⟶ Q ⟶ .par 2, w!"\\operatorname{extend}", w!"Leanify.Types.denseExtendOf", [cls 13, cls 13 Q, cls 13 (.par 2), cls 20 (.par 2)]),  -- C0 + 204
  (.real, w!"\\operatorname{nilpotencyLength}", w!"Leanify.Types.lieNilpotencyLengthOf", [cls 96 Q, cls 24, clsOver (SegB1.K0 + 55) Q]),  -- C0 + 205
  (P ⟶ .real, w!"\\operatorname{quadraticCharFun}", w!"Leanify.Types.quadraticCharFunOf", [cls 185]),  -- C0 + 206
  (.real ⟶ .real ⟶ SP, w!"\\operatorname{approxAddOrderOf}", w!"Leanify.Types.approxAddOrderOfOf", [cls 210]),  -- C0 + 207
  (.real ⟶ .real ⟶ SP, w!"\\operatorname{approxOrderOf}", w!"Leanify.Types.approxOrderOfOf", [cls (SegC1.K0 + 42)]),  -- C0 + 208
  ((.real ⟶ .real) ⟶ SP, w!"\\operatorname{addWellApproximable}", w!"Leanify.Types.addWellApproximableOf", [cls 210]),  -- C0 + 209
  ((.real ⟶ .real) ⟶ SP, w!"\\operatorname{wellApproximable}", w!"Leanify.Types.wellApproximableOf", [cls (SegC1.K0 + 42)]),  -- C0 + 210
  (.real, w!"\\operatorname{dedekindZeta_residue}", w!"Leanify.Types.dedekindZetaResidueOf", [cls 12, cls 103]),  -- C0 + 211
  (.real, w!"\\operatorname{indexRealUnits}", w!"Leanify.Types.indexRealUnitsOf", [cls 12]),  -- C0 + 212
  (P ⟶ P, w!"\\operatorname{log}", w!"Leanify.Types.cfcLogOf", [cls (SegF3.K0 + 0)]),  -- C0 + 213
  (P ⟶ P, w!"\\operatorname{abs}", w!"Leanify.Types.cfcAbsOf", [cls (SegF3.K0 + 0)]),  -- C0 + 214
  (P ⟶ .real ⟶ P, w!"\\operatorname{rpow}", w!"Leanify.Types.cfcRpowOf", [cls (SegF3.K0 + 0)]),  -- C0 + 215
  ((P ⟶ P) ⟶ (P ⟶ P) ⟶ P ⟶ P, w!"\\operatorname{lieBracket}", w!"Leanify.Types.vfLieBracketOf", [cls 145 Q, cls 26, clsOver 40 Q]),  -- C0 + 216
  ((P ⟶ P) ⟶ (P ⟶ P) ⟶ SP ⟶ P ⟶ P, w!"\\operatorname{lieBracketWithin}", w!"Leanify.Types.vfLieBracketWithinOf", [cls 145 Q, cls 26, clsOver 40 Q]),  -- C0 + 217
  (PQ ⟶ (Q ⟶ Q) ⟶ P ⟶ P, w!"\\operatorname{pullback}", w!"Leanify.Types.vfPullbackOf", [cls 145 (.par 2), cls 26, clsOver 40 (.par 2), cls 26 Q, clsOver 40 (.par 2) Q]),  -- C0 + 218
  (PQ ⟶ (Q ⟶ Q) ⟶ SP ⟶ P ⟶ P, w!"\\operatorname{pullbackWithin}", w!"Leanify.Types.vfPullbackWithinOf", [cls 145 (.par 2), cls 26, clsOver 40 (.par 2), cls 26 Q, clsOver 40 (.par 2) Q]),  -- C0 + 219
  (PQ ⟶ P ⟶ .prop, w!"\\operatorname{HarmonicAt}", w!"Leanify.Types.HarmonicAtOf", [cls 26, clsR 28, cls 26 Q, clsR 27 Q]),  -- C0 + 220
  (PQ ⟶ SP ⟶ .prop, w!"\\operatorname{HarmonicOnNhd}", w!"Leanify.Types.HarmonicOnNhdOf", [cls 26, clsR 28, cls 26 Q, clsR 27 Q]),  -- C0 + 221
  (PQ ⟶ SP ⟶ .prop, w!"\\operatorname{HarmonicContOnCl}", w!"Leanify.Types.HarmonicContOnClOf", [cls 26, clsR 28, cls 26 Q, clsR 27 Q]),  -- C0 + 222
  (PQ ⟶ SP ⟶ P ⟶ Q, w!"\\operatorname{laplacianWithin}", w!"Leanify.Types.laplacianWithinOf", [cls 26, clsR 28, cls 26 Q, clsR 27 Q]),  -- C0 + 223
  ((.real ⟶ P) ⟶ .real ⟶ P, w!"\\operatorname{gramSchmidt}", w!"Leanify.Types.gramSchmidtOf", [cls 26, clsR 28]),  -- C0 + 224
  ((.real ⟶ P) ⟶ .real ⟶ P, w!"\\operatorname{gramSchmidtNormed}", w!"Leanify.Types.gramSchmidtNormedOf", [cls 26, clsR 28]),  -- C0 + 225
  (.prop, w!"\\operatorname{HasForget_2}", w!"Leanify.Types.HasForget2Rel", [cls (SegA4.K0 + 3), cls (K0 + 24), cls (SegA4.K0 + 3) Q, cls (K0 + 24) Q]),  -- C0 + 226
  (P ⟶ .prop, w!"\\operatorname{IsCommMonObj}", w!"Leanify.Types.IsCommMonObjOn", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 7), cls (SegA4.K0 + 35)]),  -- C0 + 227
  (P ⟶ .prop, w!"\\operatorname{IsCommAddMonObj}", w!"Leanify.Types.IsCommAddMonObjOn", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 7), cls (SegA4.K0 + 35)]),  -- C0 + 228
  (P ⟶ .prop, w!"\\operatorname{IsCommComonObj}", w!"Leanify.Types.IsCommComonObjOn", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 7), cls (SegA4.K0 + 35)]),  -- C0 + 229
  (Q ⟶ P ⟶ P, w!"\\operatorname{leftAction}", w!"Leanify.Types.leftActionObjOf", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 3) Q, cls (SegA4.K0 + 7) Q, clsOver (K0 + 14) Q]),  -- C0 + 230
  (Q ⟶ P ⟶ P, w!"\\operatorname{rightAction}", w!"Leanify.Types.rightActionObjOf", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 3) Q, cls (SegA4.K0 + 7) Q, clsOver (K0 + 15) Q]),  -- C0 + 231
  (Q ⟶ P ⟶ .prop, w!"\\operatorname{ModObj}", w!"Leanify.Types.ModObjOn", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 3) Q, cls (SegA4.K0 + 7) Q, clsOver (K0 + 14) Q]),  -- C0 + 232
  (Q ⟶ P ⟶ .prop, w!"\\operatorname{AddModObj}", w!"Leanify.Types.AddModObjOn", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 3) Q, cls (SegA4.K0 + 7) Q, clsOver (K0 + 14) Q]),  -- C0 + 233
  (P ⟶ P ⟶ Q, w!"\\underline{\\operatorname{Hom}}", w!"Leanify.Types.enrichedHomOf", [cls (SegA4.K0 + 3) Q, cls (SegA4.K0 + 7) Q, clsOver (SegA4.K0 + 148) Q]),  -- C0 + 234
  (P ⟶ P, w!"\\operatorname{rightDual}", w!"Leanify.Types.rightDualOf", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 7), cls (SegA4.K0 + 126)]),  -- C0 + 235
  (P ⟶ P, w!"\\operatorname{leftDual}", w!"Leanify.Types.leftDualOf", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 7), cls (SegA4.K0 + 127)]),  -- C0 + 236
  (.prop, w!"\\operatorname{HasExactColimitsOfShape}", w!"Leanify.Types.HasExactColimitsOfShapeRel", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 3) Q]),  -- C0 + 237
  (.prop, w!"\\operatorname{HasExactLimitsOfShape}", w!"Leanify.Types.HasExactLimitsOfShapeRel", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 3) Q]),  -- C0 + 238
  (.prop, w!"\\operatorname{ChosenEndsOfShape}", w!"Leanify.Types.ChosenEndsOfShapeRel", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 3) Q]),  -- C0 + 239
  (.prop, w!"\\operatorname{ChosenCoendsOfShape}", w!"Leanify.Types.ChosenCoendsOfShapeRel", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 3) Q]),  -- C0 + 240
  (SQ ⟶ .prop, w!"\\operatorname{IsIPCOfShape}", w!"Leanify.Types.IsIPCOfShapeRel", [cls (SegA4.K0 + 3)]),  -- C0 + 241
  (P ⟶ P, w!"\\operatorname{fibrantResolution}", w!"Leanify.Types.fibrantResolutionOf", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 135)]),  -- C0 + 242
  (P ⟶ P, w!"\\operatorname{cofibrantResolution}", w!"Leanify.Types.cofibrantResolutionOf", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 135)]),  -- C0 + 243
  (PQ ⟶ .prop, w!"\\operatorname{Functorial}", w!"Leanify.Types.FunctorialOf", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 3) Q]),  -- C0 + 244
  (PQ ⟶ .prop, w!"\\operatorname{HasConicalProduct}", w!"Leanify.Types.HasConicalProductFam", [cls (SegA4.K0 + 3) (.par 2), cls (SegA4.K0 + 7) (.par 2), cls (SegA4.K0 + 3) Q, clsOver (K0 + 16) (.par 2) Q]),  -- C0 + 245
  (P ⟶ P ⟶ .prop, w!"\\operatorname{CanonicallyOverClass}", w!"Leanify.Types.CanonicallyOverClassOn", [cls (SegA4.K0 + 3)]),  -- C0 + 246
  (P ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{IsOverTower}", w!"Leanify.Types.IsOverTowerOn", [cls (SegA4.K0 + 3)]),  -- C0 + 247
  ((P ⟶ (Q ⟶ .par 2)) ⟶ .prop, w!"\\operatorname{SummableUniformly}", w!"Leanify.Types.SummableUniformlyFamOf", [cls 169 (.par 2), cls 144 (.par 2)]),  -- C0 + 248
  ((P ⟶ (Q ⟶ .par 2)) ⟶ .prop, w!"\\operatorname{SummableLocallyUniformly}", w!"Leanify.Types.SummableLocallyUniformlyFamOf", [cls 13 Q, cls 169 (.par 2), cls 144 (.par 2)]),  -- C0 + 249
  ((P ⟶ (Q ⟶ .par 2)) ⟶ .prop, w!"\\operatorname{MultipliableUniformly}", w!"Leanify.Types.MultipliableUniformlyFamOf", [cls 11 (.par 2), cls 144 (.par 2)]),  -- C0 + 250
  ((P ⟶ (Q ⟶ .par 2)) ⟶ .prop, w!"\\operatorname{MultipliableLocallyUniformly}", w!"Leanify.Types.MultipliableLocallyUniformlyFamOf", [cls 13 Q, cls 11 (.par 2), cls 144 (.par 2)]),  -- C0 + 251
  ((P ⟶ (Q ⟶ .par 2)) ⟶ (.par 2 ⟶ .prop) ⟶ .prop, w!"\\operatorname{IsCompactOpenCovered}", w!"Leanify.Types.CompactOpenCoveredFamOf", [cls 13 Q]),  -- C0 + 252
  ((P ⟶ (Q ⟶ .par 2)) ⟶ (.par 2 ⟶ .prop) ⟶ P ⟶ P ⟶ Q ⟶ P, w!"\\operatorname{hittingBtwn}", w!"Leanify.Types.hittingBtwnFamOf", [cls 200]),  -- C0 + 253
  (PQ ⟶ .prop, w!"\\operatorname{HasEval}", w!"Leanify.Types.HasEvalFam", [cls 11 Q, cls 13 Q]),  -- C0 + 254
  (PQ ⟶ .prop, w!"\\operatorname{NonTorsionWeight}", w!"Leanify.Types.NonTorsionWeightFam", [cls 169 Q]),  -- C0 + 255
  (PQ ⟶ SP ⟶ P ⟶ .prop, w!"\\operatorname{IsMulIndecomposable}", w!"Leanify.Types.MulIndecomposableFam", [cls 3 Q]),  -- C0 + 256
  (PQ ⟶ SP ⟶ P ⟶ .prop, w!"\\operatorname{IsAddIndecomposable}", w!"Leanify.Types.AddIndecomposableFam", [cls 167 Q]),  -- C0 + 257
  (PQ ⟶ .prop, w!"\\operatorname{Maximal}", w!"Leanify.Types.MaxLinIndepFam", [cls 10 (.par 2), cls 24 Q, clsOver 35 (.par 2) Q]),  -- C0 + 258
  (PQ ⟶ .par 2, w!"\\operatorname{discr}", w!"Leanify.Types.discrFam", [cls 11 (.par 2), cls 11 Q, clsOver 37 (.par 2) Q, cls 21]),  -- C0 + 259
  (PQ ⟶ P ⟶ P ⟶ .par 2, w!"\\operatorname{traceMatrix}", w!"Leanify.Types.traceEntryFam", [cls 11 (.par 2), cls 11 Q, clsOver 37 (.par 2) Q]),  -- C0 + 260
  (PQ ⟶ (P ⟶ .par 2) ⟶ .prop, w!"\\operatorname{IsTrivialRelation}", w!"Leanify.Types.TrivialRelationFam", [cls 11 Q, cls 24 (.par 2), clsOver 35 Q (.par 2), cls 21]),  -- C0 + 261
  (PQ ⟶ PQ ⟶ .prop, w!"\\operatorname{Lex}", w!"Leanify.Types.PiLexOf", [cls 31, cls 31 Q]),  -- C0 + 262
  (P ⟶ Q ⟶ P ⟶ Q, w!"\\operatorname{mulSingle}", w!"Leanify.Types.mulSingleFam", [cls 1 Q]),  -- C0 + 263
  (PQ ⟶ (P ⟶ .par 2) ⟶ Q ⟶ .par 2, w!"\\operatorname{mapDomain}", w!"Leanify.Types.tendstoCofiniteMapDomainOf", [cls 169 (.par 2)]),  -- C0 + 264
  (PQ ⟶ P ⟶ P ⟶ Q, w!"\\operatorname{shift}", w!"Leanify.Types.fullShiftOf", [cls 167]),  -- C0 + 265
  (PQ ⟶ P ⟶ P ⟶ Q, w!"\\operatorname{mulShift}", w!"Leanify.Types.fullMulShiftOf", [cls 3]),  -- C0 + 266
  (PQ ⟶ SP ⟶ PQ ⟶ .prop, w!"\\operatorname{cylinder}", w!"Leanify.Types.InFullShiftCylinderOf", []),  -- C0 + 267
  ((P ⟶ SQ) ⟶ .prop, w!"\\operatorname{IsInternal}", w!"Leanify.Types.IsInternalFam", [cls 169 Q]),  -- C0 + 268
  ((P ⟶ SQ) ⟶ SQ ⟶ .prop, w!"\\operatorname{IsHomogeneous}", w!"Leanify.Types.HomogeneousSubFam", [cls 169 Q]),  -- C0 + 269
  ((P ⟶ SQ) ⟶ P ⟶ SQ, w!"\\operatorname{accumulate}", w!"Leanify.Types.accumulateFam", [cls 30]),  -- C0 + 270
  ((P ⟶ SQ) ⟶ P ⟶ SQ, w!"\\operatorname{dissipate}", w!"Leanify.Types.dissipateFam", [cls 30]),  -- C0 + 271
  ((P ⟶ SQ) ⟶ SP ⟶ .prop, w!"\\operatorname{IsBasis}", w!"Leanify.Types.IsBasisFam", []),  -- C0 + 272
  ((P ⟶ SQ) ⟶ SP ⟶ .prop, w!"\\operatorname{IsCountableBasis}", w!"Leanify.Types.IsCountableBasisFam", []),  -- C0 + 273
  ((P ⟶ SQ) ⟶ .prop, w!"\\operatorname{IsAntitoneBasis}", w!"Leanify.Types.IsAntitoneBasisFam", [cls 32]),  -- C0 + 274
  ((P ⟶ SQ) ⟶ (P ⟶ SQ) ⟶ .prop, w!"\\operatorname{IsFiltration}", w!"Leanify.Types.IsFiltrationFam", [cls 32]),  -- C0 + 275
  ((P ⟶ SQ) ⟶ (P ⟶ SQ) ⟶ .prop, w!"\\operatorname{IsRingFiltration}", w!"Leanify.Types.IsRingFiltrationFam", [cls 167, cls 33, cls 10 Q]),  -- C0 + 276
  ((P ⟶ SQ) ⟶ .prop, w!"\\operatorname{HasOpenLowerSections}", w!"Leanify.Types.HasOpenLowerSectionsOf", [cls 13]),  -- C0 + 277
  ((P ⟶ SQ) ⟶ SP ⟶ .prop, w!"\\operatorname{HasOpenLowerSectionsOn}", w!"Leanify.Types.HasOpenLowerSectionsOnOf", [cls 13]),  -- C0 + 278
  ((P ⟶ SQ) ⟶ .prop, w!"\\operatorname{HasOpenCGraph}", w!"Leanify.Types.HasOpenCGraphOf", [cls 13, cls 13 Q]),  -- C0 + 279
  ((.real ⟶ SP) ⟶ .real ⟶ SP, w!"\\operatorname{disjointed}", w!"Leanify.Types.disjointedSeq", []),  -- C0 + 280
  ((.real ⟶ SP) ⟶ .real ⟶ (SP ⟶ .prop), w!"\\operatorname{memPartition}", w!"Leanify.Types.memPartitionSeq", []),  -- C0 + 281
  ((.real ⟶ SP) ⟶ .real ⟶ P ⟶ SP, w!"\\operatorname{memPartitionSet}", w!"Leanify.Types.memPartitionSetSeq", []),  -- C0 + 282
  ((.real ⟶ P) ⟶ (.real ⟶ P) ⟶ .real, w!"\\operatorname{firstDiff}", w!"Leanify.Types.firstDiffSeq", []),  -- C0 + 283
  ((.real ⟶ P) ⟶ .real ⟶ (.real ⟶ P) ⟶ .prop, w!"\\operatorname{cylinder}", w!"Leanify.Types.InPiNatCylinderSeq", []),  -- C0 + 284
  (P ⟶ P ⟶ P ⟶ .real ⟶ P, w!"\\operatorname{arithGeom}", w!"Leanify.Types.arithGeomOf", [cls 0, cls 6]),  -- C0 + 285
  ((.real ⟶ P) ⟶ .prop, w!"\\operatorname{IsEllipticNet}", w!"Leanify.Types.IsEllipticNetOf", [cls 11]),  -- C0 + 286
  ((.real ⟶ P) ⟶ (.real ⟶ .prop) ⟶ .prop, w!"\\operatorname{HasUnitSpeedOn}", w!"Leanify.Types.HasUnitSpeedOnOf", [cls 196]),  -- C0 + 287
  (PQ ⟶ SP ⟶ P ⟶ .real ⟶ Q, w!"\\operatorname{naturalParameterization}", w!"Leanify.Types.naturalParameterizationOf", [cls 34, cls 196 Q]),  -- C0 + 288
  (PQ ⟶ SP ⟶ P ⟶ Q, w!"\\operatorname{extendFrom}", w!"Leanify.Types.extendFromOf", [cls 13, cls 13 Q]),  -- C0 + 289
  ((SP ⟶ .prop) ⟶ .prop, w!"\\operatorname{IsBlockSystem}", w!"Leanify.Types.IsAddBlockSystemOf", [cls 168 Q, clsOver (SegB1.K0 + 54) Q]),  -- C0 + 290
  ((SP ⟶ .prop) ⟶ .prop, w!"\\operatorname{GroupFilterBasis}", w!"Leanify.Types.IsGroupFilterBasisOf", [cls 4]),  -- C0 + 291
  ((SP ⟶ .prop) ⟶ .prop, w!"\\operatorname{AddGroupFilterBasis}", w!"Leanify.Types.IsAddGroupFilterBasisOf", [cls 168]),  -- C0 + 292
  ((SP ⟶ .prop) ⟶ .prop, w!"\\operatorname{RingFilterBasis}", w!"Leanify.Types.IsRingFilterBasisOf", [cls 10]),  -- C0 + 293
  (SP ⟶ (SP ⟶ .prop), w!"\\operatorname{countableBasis}", w!"Leanify.Types.countableBasisOf", [cls 13, cls 63]),  -- C0 + 294
  (SP ⟶ (SP ⟶ .prop), w!"\\operatorname{countableGeneratingSet}", w!"Leanify.Types.countableGeneratingSetOf", [cls 85, cls (SegC1.K0 + 22)]),  -- C0 + 295
  (SP ⟶ .real ⟶ SP, w!"\\operatorname{natGeneratingSequence}", w!"Leanify.Types.natGeneratingSequenceOf", [cls 85, cls (SegC1.K0 + 22)]),  -- C0 + 296
  (SP ⟶ .real ⟶ (SP ⟶ .prop), w!"\\operatorname{countablePartition}", w!"Leanify.Types.countablePartitionOf", [cls 85, cls (SegC1.K0 + 22)]),  -- C0 + 297
  (P ⟶ .real ⟶ SP, w!"\\operatorname{countablePartitionSet}", w!"Leanify.Types.countablePartitionSetOf", [cls 85, cls (SegC1.K0 + 22)]),  -- C0 + 298
  (SP ⟶ (.real ⟶ .prop) ⟶ SP, w!"\\operatorname{countablyGeneratedAtom}", w!"Leanify.Types.countablyGeneratedAtomOf", [cls 85, cls (SegC1.K0 + 22)])  -- C0 + 299
]
def table4 : List (Ty × Codes × Codes × List Ty) := [
  (SP ⟶ (SP ⟶ .prop), w!"\\operatorname{upperBasis}", w!"Leanify.Types.upperBasisOf", [cls 32]),  -- C0 + 300
  (SP ⟶ (SP ⟶ .prop), w!"\\operatorname{lowerBasis}", w!"Leanify.Types.lowerBasisOf", [cls 32]),  -- C0 + 301
  (SP ⟶ (SP ⟶ .prop), w!"\\operatorname{lawsonBasis}", w!"Leanify.Types.lawsonBasisOf", [cls 32]),  -- C0 + 302
  ((P ⟶ P) ⟶ .prop, w!"\\operatorname{FixedPointFree}", w!"Leanify.Types.FixedPointFreeOf", [cls 1]),  -- C0 + 303
  ((P ⟶ P) ⟶ P ⟶ P, w!"\\operatorname{commutatorMap}", w!"Leanify.Types.commutatorMapOf", [cls 4]),  -- C0 + 304
  (SQ ⟶ P ⟶ .prop, w!"\\operatorname{Supports}", w!"Leanify.Types.SupportsOf", [cls 4 (.par 2), clsOver 178 (.par 2), clsOver 178 (.par 2) Q]),  -- C0 + 305
  (SQ ⟶ P ⟶ .prop, w!"\\operatorname{Supports}", w!"Leanify.Types.AddSupportsOf", [cls 167 (.par 2), clsOver (SegB1.K0 + 54) (.par 2), clsOver (SegB1.K0 + 54) (.par 2) Q]),  -- C0 + 306
  (.real, w!"\\operatorname{rank}", w!"Leanify.Types.groupRankOf", [cls 4]),  -- C0 + 307
  (.real, w!"\\operatorname{rank}", w!"Leanify.Types.addGroupRankOf", [cls 168]),  -- C0 + 308
  (MAT ⟶ .prop, w!"\\operatorname{IsParabolic}", w!"Leanify.Types.IsParabolicOf", [cls 11, cls 182 Q, cls 183 Q]),  -- C0 + 309
  (MAT ⟶ .prop, w!"\\operatorname{IsElliptic}", w!"Leanify.Types.IsEllipticOf", [cls 11, cls 32, cls 182 Q, cls 183 Q]),  -- C0 + 310
  (MAT ⟶ .prop, w!"\\operatorname{IsHyperbolic}", w!"Leanify.Types.IsHyperbolicOf", [cls 11, cls 32, cls 182 Q, cls 183 Q]),  -- C0 + 311
  (MAT ⟶ P, w!"\\operatorname{parabolicEigenvalue}", w!"Leanify.Types.parabolicEigenvalueOf", [cls 12, cls 182 Q, cls 183 Q]),  -- C0 + 312
  ((Q ⟶ Q) ⟶ MAT, w!"P", w!"Leanify.Types.permMatrixOf", [cls 10, cls 182 Q, cls 183 Q]),  -- C0 + 313
  (PQ ⟶ (P ⟶ P ⟶ P) ⟶ (Q ⟶ Q ⟶ Q) ⟶ .prop, w!"\\operatorname{Semiconj_2}", w!"Leanify.Types.Semiconj2Of", []),  -- C0 + 314
  ((P ⟶ P ⟶ .prop) ⟶ (Q ⟶ Q ⟶ .prop) ⟶ PQ ⟶ .prop, w!"\\operatorname{Fibration}", w!"Leanify.Types.FibrationOf", []),  -- C0 + 315
  ((Q ⟶ Q ⟶ .prop) ⟶ PQ ⟶ RP, w!"\\operatorname{Preimage}", w!"Leanify.Types.preimageRelOf", []),  -- C0 + 316
  ((P ⟶ (Q ⟶ .par 2)) ⟶ SP ⟶ SQ ⟶ P ⟶ Q ⟶ .prop, w!"\\operatorname{IsSaddlePointOn}", w!"Leanify.Types.SaddlePointOnFamOf", [cls 32 (.par 2)]),  -- C0 + 317
  (PQ ⟶ P, w!"\\operatorname{argmax}", w!"Leanify.Types.argmaxOf", [cls 20, cls 31 Q, cls (SegA1.K0 + 32) Q]),  -- C0 + 318
  (.real ⟶ SP, w!"\\operatorname{box}", w!"Leanify.Types.hollowBoxOf", [cls 10, cls 33, cls 201]),  -- C0 + 319
  (PQ ⟶ cls (K0 + 19) ⟶ SP, w!"\\operatorname{sigmaFiniteSet}", w!"Leanify.Types.aefinSigmaFiniteSetOf", [cls 85, cls 13 Q, cls 7 Q, cls 17 Q]),  -- C0 + 320
  (SQ ⟶ .prop, w!"\\operatorname{CountableOrCountablyGenerated}", w!"Leanify.Types.CountableOrCountablyGeneratedOf", [cls 85]),  -- C0 + 321
  (.real ⟶ POL, w!"\\operatorname{bernoulli}", w!"Leanify.Types.bernoulliPolyOf", [cls 12, cls 58]),  -- C0 + 322
  (.real ⟶ .real, w!"\\zeta", w!"Leanify.Types.dedekindZetaRealOf", [cls 12, cls 103]),  -- C0 + 323
  (PQ ⟶ .prop, w!"\\operatorname{IsCocycle_1}", w!"Leanify.Types.IsCocycle1Of", [cls 4, cls 24 Q, clsOver 178 P Q]),  -- C0 + 324
  (PQ ⟶ .prop, w!"\\operatorname{IsCoboundary_1}", w!"Leanify.Types.IsCoboundary1Of", [cls 4, cls 24 Q, clsOver 178 P Q]),  -- C0 + 325
  (PQ ⟶ .prop, w!"\\operatorname{IsMulCocycle_1}", w!"Leanify.Types.IsMulCocycle1Of", [cls 4, cls 5 Q, clsOver 178 P Q]),  -- C0 + 326
  (PQ ⟶ .prop, w!"\\operatorname{IsMulCoboundary_1}", w!"Leanify.Types.IsMulCoboundary1Of", [cls 4, cls 5 Q, clsOver 178 P Q]),  -- C0 + 327
  (P ⟶ .prop, w!"\\operatorname{IsBoundary_0}", w!"Leanify.Types.IsBoundary0Of", [cls 24, cls 4 Q, clsOver 178 Q]),  -- C0 + 328
  (P ⟶ .prop, w!"\\operatorname{Away}", w!"Leanify.Types.IsAwayOf", [cls 11, cls 11 Q, clsOver 37 P Q]),  -- C0 + 329
  (P ⟶ Q, w!"\\operatorname{invSelf}", w!"Leanify.Types.awayInvSelfOf", [cls 11, cls 11 Q, clsOver 37 P Q]),  -- C0 + 330
  (P ⟶ .real ⟶ Q, w!"\\operatorname{selfZPow}", w!"Leanify.Types.awaySelfZPowOf", [cls 11, cls 11 Q, clsOver 37 P Q]),  -- C0 + 331
  (POL ⟶ (P ⟶ .real) ⟶ .real ⟶ .real, w!"\\operatorname{gaussNorm}", w!"Leanify.Types.gaussNormOf", [cls 10]),  -- C0 + 332
  (POL ⟶ .real ⟶ POL ⟶ .prop, w!"\\operatorname{IsSeparableContraction}", w!"Leanify.Types.IsSeparableContractionOf", [cls 11]),  -- C0 + 333
  (POL ⟶ .real ⟶ .real, w!"\\operatorname{degree}", w!"Leanify.Types.separableContractionDegreeOf", [cls 11]),  -- C0 + 334
  (P ⟶ P, w!"\\operatorname{divRadical}", w!"Leanify.Types.divRadicalOf", [cls 59, cls (SegB2.K0 + 3)]),  -- C0 + 335
  (P ⟶ .real, w!"\\mu", w!"Leanify.Types.ufmMoebiusOf", [cls 11, cls 53]),  -- C0 + 336
  (PQ ⟶ PQ ⟶ P ⟶ Q, w!"\\star", w!"Leanify.Types.ringConvolutionOf", [cls 3, cls 10 Q, cls 13 Q]),  -- C0 + 337
  (PQ ⟶ PQ ⟶ P ⟶ Q, w!"\\star", w!"Leanify.Types.addRingConvolutionOf", [cls 167, cls 10 Q, cls 13 Q]),  -- C0 + 338
  (P ⟶ RP, w!"\\operatorname{mulFiber}", w!"Leanify.Types.mulFiberRelOf", [cls 3]),  -- C0 + 339
  (P ⟶ RP, w!"\\operatorname{addFiber}", w!"Leanify.Types.addFiberRelOf", [cls 167]),  -- C0 + 340
  (.real ⟶ P, w!"\\operatorname{denseSeq}", w!"Leanify.Types.denseSeqOf", [cls 13, cls 65, cls 20]),  -- C0 + 341
  (SP ⟶ .prop, w!"\\operatorname{CWComplex}", w!"Leanify.Types.IsCWComplexOf", [cls 13]),  -- C0 + 342
  (SP ⟶ SP ⟶ .prop, w!"\\operatorname{RelCWComplex}", w!"Leanify.Types.IsRelCWComplexOf", [cls 13]),  -- C0 + 343
  (SP ⟶ SP ⟶ .prop, w!"\\operatorname{Finite}", w!"Leanify.Types.IsFiniteRelCWComplexOf", [cls 13]),  -- C0 + 344
  (SP ⟶ SP ⟶ .prop, w!"\\operatorname{FiniteType}", w!"Leanify.Types.IsFiniteTypeRelCWComplexOf", [cls 13]),  -- C0 + 345
  (SP ⟶ SP ⟶ .prop, w!"\\operatorname{FiniteDimensional}", w!"Leanify.Types.IsFiniteDimensionalRelCWComplexOf", [cls 13]),  -- C0 + 346
  (.real ⟶ SP, w!"\\operatorname{compactCovering}", w!"Leanify.Types.compactCoveringOf", [cls 13, cls 75]),  -- C0 + 347
  (PQ ⟶ SQ ⟶ .prop, w!"\\operatorname{IsCoveringMapOn}", w!"Leanify.Types.IsCoveringMapOnOf", [cls 13, cls 13 Q]),  -- C0 + 348
  (PQ ⟶ SP ⟶ .prop, w!"\\operatorname{IsLocalHomeomorphOn}", w!"Leanify.Types.IsLocalHomeomorphOnOf", [cls 13, cls 13 Q]),  -- C0 + 349
  ((Q ⟶ P) ⟶ P ⟶ .prop, w!"\\operatorname{IsEvenlyCovered}", w!"Leanify.Types.IsEvenlyCoveredOf", [cls 13, cls 13 Q]),  -- C0 + 350
  (PQ ⟶ .prop, w!"\\operatorname{IsQuotientCoveringMap}", w!"Leanify.Types.IsQuotientCoveringMapOf", [cls 13, cls 13 Q, cls 4 (.par 2), clsOver 178 (.par 2)]),  -- C0 + 351
  (PQ ⟶ .prop, w!"\\operatorname{IsAddQuotientCoveringMap}", w!"Leanify.Types.IsAddQuotientCoveringMapOf", [cls 13, cls 13 Q, cls 168 (.par 2), clsOver (SegB1.K0 + 54) (.par 2)]),  -- C0 + 352
  (.prop, w!"\\operatorname{LocallyCompactPair}", w!"Leanify.Types.LocallyCompactPairOf", [cls 13, cls 13 Q]),  -- C0 + 353
  (PQ ⟶ .prop, w!"\\operatorname{IsHomeomorphicTrivialFiberBundle}", w!"Leanify.Types.IsHomeomorphicTrivialFiberBundleOf", [cls 13, cls 13 Q, cls 13 (.par 2)]),  -- C0 + 354
  (P, w!"\\operatorname{e}", w!"Leanify.Types.hspaceUnitOf", [cls 13, cls (SegC3.K0 + 15)]),  -- C0 + 355
  ((P ⟶ P) ⟶ P ⟶ P, w!"\\operatorname{efixedPoint}", w!"Leanify.Types.efixedPointOf", [cls 211]),  -- C0 + 356
  ((P ⟶ P) ⟶ SP ⟶ P ⟶ P, w!"\\operatorname{efixedPoint'}", w!"Leanify.Types.efixedPointOnOf", [cls 211]),  -- C0 + 357
  (P, w!"\\operatorname{genericPoint}", w!"Leanify.Types.genericPointOf", [cls 13, cls 140, cls 111]),  -- C0 + 358
  (SP ⟶ P, w!"\\operatorname{genericPoint}", w!"Leanify.Types.irreducibleGenericPointOf", [cls 13, cls 140, cls 20]),  -- C0 + 359
  (.real, w!"\\operatorname{rank}", w!"Leanify.Types.lieAlgebraRankOf", [cls 96, cls 11 Q, clsOver 97 Q]),  -- C0 + 360
  (P ⟶ .prop, w!"\\operatorname{IsRegular}", w!"Leanify.Types.LieIsRegularOf", [cls 96, cls 11 Q, clsOver 97 Q]),  -- C0 + 361
  (P ⟶ P, w!"\\operatorname{sqrt}", w!"Leanify.Types.rclikeSqrtOf", [cls 38]),  -- C0 + 362
  (SP ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{IsVisible}", w!"Leanify.Types.VisibleOf", [cls 26, clsR 27]),  -- C0 + 363
  (P ⟶ POL, w!"\\operatorname{prodXSubSMul}", w!"Leanify.Types.prodXSubSMulOf", [cls 4 Q, cls 21 Q, cls 11, clsOver (K0 + 58) Q]),  -- C0 + 364
  (P ⟶ .real, w!"\\operatorname{pointCount}", w!"Leanify.Types.pointCountOf", [clsOver (K0 + 59) Q]),  -- C0 + 365
  (Q ⟶ SP ⟶ .real, w!"\\operatorname{lineCount}", w!"Leanify.Types.lineCountOf", [clsOver (K0 + 59) Q]),  -- C0 + 366
  (P ⟶ P ⟶ Q, w!"\\operatorname{mkPoint}", w!"Leanify.Types.meetPointOf", [cls 20 Q, clsOver (K0 + 59) Q, clsOver (K0 + 61) Q]),  -- C0 + 367
  (Q ⟶ Q ⟶ P, w!"\\operatorname{mkLine}", w!"Leanify.Types.joinLineOf", [cls 20, clsOver (K0 + 59) Q, clsOver (K0 + 62) Q]),  -- C0 + 368
  (P ⟶ SQ ⟶ .prop, w!"\\operatorname{IsLprojection}", w!"Leanify.Types.IsLprojectionOf", [cls 10, cls 26 Q, clsOver 35 P Q]),  -- C0 + 369
  (P ⟶ SQ ⟶ .prop, w!"\\operatorname{IsMprojection}", w!"Leanify.Types.IsMprojectionOf", [cls 10, cls 26 Q, clsOver 35 P Q]),  -- C0 + 370
  (P ⟶ SQ ⟶ .prop, w!"\\operatorname{IsSMulRegular}", w!"Leanify.Types.IsSMulRegularOf", [cls 10, cls 24 Q, clsOver 35 P Q]),  -- C0 + 371
  (P ⟶ SQ ⟶ .prop, w!"\\operatorname{IsTorsionBy}", w!"Leanify.Types.IsTorsionByOf", [cls 10, cls 24 Q, clsOver 35 P Q]),  -- C0 + 372
  (SP ⟶ SQ ⟶ .prop, w!"\\operatorname{IsTorsionBySet}", w!"Leanify.Types.IsTorsionBySetOf", [cls 10, cls 24 Q, clsOver 35 P Q]),  -- C0 + 373
  (P ⟶ SQ ⟶ .prop, w!"\\operatorname{IsVAddRegular}", w!"Leanify.Types.IsVAddRegularOf", [cls 167, clsOver (SegB1.K0 + 54) P Q]),  -- C0 + 374
  (POL ⟶ SQ ⟶ .prop, w!"\\operatorname{IsSplittingField}", w!"Leanify.Types.IsSplittingFieldOf", [cls 12, cls 12 Q, clsOver 37 P Q]),  -- C0 + 375
  (P ⟶ P, w!"\\operatorname{invOf}", w!"Leanify.Types.invOfOf", [cls 3]),  -- C0 + 376
  (SP ⟶ .prop, w!"\\operatorname{HasMemOrNegMem}", w!"Leanify.Types.HasMemOrNegMemOf", [cls 168]),  -- C0 + 377
  (SP ⟶ .prop, w!"\\operatorname{HasMemOrInvMem}", w!"Leanify.Types.HasMemOrInvMemOf", [cls 4]),  -- C0 + 378
  (PQ ⟶ .prop, w!"\\operatorname{IsLocalHom}", w!"Leanify.Types.IsLocalHomOf", [cls 3, cls 3 Q]),  -- C0 + 379
  (PQ ⟶ .prop, w!"\\operatorname{CauSeq.IsComplete}", w!"Leanify.Types.CauSeqIsCompleteOf", [cls 10, cls 12 Q, cls 34 Q]),  -- C0 + 380
  (POL ⟶ P, w!"\\operatorname{rootOfSplits}", w!"Leanify.Types.rootOfSplitsOf", [cls 11]),  -- C0 + 381
  (P ⟶ P ⟶ P ⟶ POL, w!"\\operatorname{linePolynomial}", w!"Leanify.Types.linePolynomialOf", [cls 11]),  -- C0 + 382
  (PQ ⟶ P ⟶ Q, w!"\\operatorname{balance}", w!"Leanify.Types.balanceOf", [cls 21, cls 12 Q, cls 58 Q]),  -- C0 + 383
  (.real ⟶ SEQ ⟶ P, w!"\\operatorname{partialProd}", w!"Leanify.Types.partialProdOf", [cls 3]),  -- C0 + 384
  (.real ⟶ SEQ ⟶ P, w!"\\operatorname{partialSum}", w!"Leanify.Types.partialSumOf", [cls 167]),  -- C0 + 385
  (SP ⟶ .prop, w!"\\operatorname{UniqueDiffOn}", w!"Leanify.Types.UniqueDiffOnOf", [cls 145 Q, cls 26, clsOver 40 Q]),  -- C0 + 386
  (SP ⟶ P ⟶ .prop, w!"\\operatorname{UniqueDiffWithinAt}", w!"Leanify.Types.UniqueDiffWithinAtOf", [cls 145 Q, cls 26, clsOver 40 Q]),  -- C0 + 387
  (SEQ ⟶ .real ⟶ (.real ⟶ .prop) ⟶ .real ⟶ P, w!"\\operatorname{taylorCoeffWithin}", w!"Leanify.Types.taylorCoeffWithinOf", [cls 26, clsR 27]),  -- C0 + 388
  (SEQ ⟶ (P ⟶ P) ⟶ .prop, w!"\\operatorname{IsIntegralCurve}", w!"Leanify.Types.IsIntegralCurveOf", [cls 26, clsR 27]),  -- C0 + 389
  (SEQ ⟶ (P ⟶ P) ⟶ (.real ⟶ .prop) ⟶ .prop, w!"\\operatorname{IsIntegralCurveOn}", w!"Leanify.Types.IsIntegralCurveOnOf", [cls 26, clsR 27]),  -- C0 + 390
  (SEQ ⟶ (P ⟶ P) ⟶ .real ⟶ .prop, w!"\\operatorname{IsIntegralCurveAt}", w!"Leanify.Types.IsIntegralCurveAtOf", [cls 26, clsR 27]),  -- C0 + 391
  (SEQ ⟶ .real ⟶ .real ⟶ .real ⟶ P, w!"\\operatorname{fourierCoeffOn}", w!"Leanify.Types.fourierCoeffOnOf", [cls 26, clsOver 40 C]),  -- C0 + 392
  ((P ⟶ .real) ⟶ SP ⟶ (.real ⟶ .real) ⟶ .prop, w!"\\operatorname{UniformConvexOn}", w!"Leanify.Types.UniformConvexOnOf", [cls 26, clsR 27]),  -- C0 + 393
  ((P ⟶ .real) ⟶ SP ⟶ (.real ⟶ .real) ⟶ .prop, w!"\\operatorname{UniformConcaveOn}", w!"Leanify.Types.UniformConcaveOnOf", [cls 26, clsR 27]),  -- C0 + 394
  (.real ⟶ SP ⟶ .prop, w!"\\operatorname{ApproxAddSubgroup}", w!"Leanify.Types.IsApproximateAddSubgroupOf", [cls 168]),  -- C0 + 395
  (SP ⟶ SP, w!"\\operatorname{addSpan}", w!"Leanify.Types.addSpanOf", [cls 24, cls 21]),  -- C0 + 396
  (SP ⟶ SP, w!"\\operatorname{mulSpan}", w!"Leanify.Types.mulSpanOf", [cls 5, cls 21]),  -- C0 + 397
  (PQ ⟶ .real ⟶ SP ⟶ SQ ⟶ .prop, w!"\\operatorname{IsAddFreimanHom}", w!"Leanify.Types.IsAddFreimanHomOf", [cls 169, cls 169 Q]),  -- C0 + 398
  (PQ ⟶ .real ⟶ SP ⟶ SQ ⟶ .prop, w!"\\operatorname{IsAddFreimanIso}", w!"Leanify.Types.IsAddFreimanIsoOf", [cls 169, cls 169 Q])  -- C0 + 399
]
def table5 : List (Ty × Codes × Codes × List Ty) := [
  (PQ ⟶ .real ⟶ SP ⟶ SQ ⟶ .prop, w!"\\operatorname{IsMulFreimanHom}", w!"Leanify.Types.IsMulFreimanHomOf", [cls 80, cls 80 Q]),  -- C0 + 400
  (PQ ⟶ .real ⟶ SP ⟶ SQ ⟶ .prop, w!"\\operatorname{IsMulFreimanIso}", w!"Leanify.Types.IsMulFreimanIsoOf", [cls 80, cls 80 Q]),  -- C0 + 401
  ((SP ⟶ .prop) ⟶ .prop, w!"\\operatorname{ExchangeProperty}", w!"Leanify.Types.ExchangePropertyOf", []),  -- C0 + 402
  ((SP ⟶ .prop) ⟶ SP ⟶ .prop, w!"\\operatorname{ExistsMaximalSubsetProperty}", w!"Leanify.Types.ExistsMaximalSubsetPropertyOf", []),  -- C0 + 403
  ((SP ⟶ .prop) ⟶ .real ⟶ .prop, w!"\\operatorname{Sized}", w!"Leanify.Types.SizedOf", []),  -- C0 + 404
  ((SP ⟶ .prop) ⟶ (.real ⟶ .prop) ⟶ .prop, w!"\\operatorname{IsIntersectingOf}", w!"Leanify.Types.IsIntersectingOfOf", []),  -- C0 + 405
  (.real ⟶ SP ⟶ (SP ⟶ .prop), w!"\\operatorname{powersetCard}", w!"Leanify.Types.setPowersetCardOf", []),  -- C0 + 406
  (MAT ⟶ cls 181 Q, w!"\\operatorname{toGraph}", w!"Leanify.Types.adjToGraphOf", [cls 10, cls 115]),  -- C0 + 407
  (GR ⟶ PQ ⟶ cls 181 Q, w!"\\operatorname{map}", w!"Leanify.Types.mapGraphOf", []),  -- C0 + 408
  (SP ⟶ SQ ⟶ .prop, w!"\\operatorname{ManyOneReducible}", w!"Leanify.Types.ManyOneReducibleOf", [cls (K0 + 17), cls (K0 + 17) Q]),  -- C0 + 409
  (SP ⟶ SQ ⟶ .prop, w!"\\operatorname{ManyOneEquiv}", w!"Leanify.Types.ManyOneEquivOf", [cls (K0 + 17), cls (K0 + 17) Q]),  -- C0 + 410
  (SP ⟶ SQ ⟶ .prop, w!"\\operatorname{OneOneReducible}", w!"Leanify.Types.OneOneReducibleOf", [cls (K0 + 17), cls (K0 + 17) Q]),  -- C0 + 411
  (SP ⟶ SQ ⟶ .prop, w!"\\operatorname{OneOneEquiv}", w!"Leanify.Types.OneOneEquivOf", [cls (K0 + 17), cls (K0 + 17) Q]),  -- C0 + 412
  (SP ⟶ .prop, w!"\\operatorname{REPred}", w!"Leanify.Types.REPredSetOf", [cls (K0 + 17)]),  -- C0 + 413
  (PQ ⟶ .prop, w!"\\operatorname{PrimrecBounded}", w!"Leanify.Types.PrimrecBoundedOf", [cls (K0 + 17), cls (K0 + 17) Q]),  -- C0 + 414
  ((Q ⟶ P) ⟶ MAT ⟶ Q ⟶ P, w!"\\operatorname{vecMul}", w!"Leanify.Types.vecMulOf", [cls 10, cls 182 Q]),  -- C0 + 415
  (SP ⟶ SQ ⟶ (P ⟶ Q ⟶ .prop), w!"\\operatorname{prod}", w!"Leanify.Types.setProdRelOf", []),  -- C0 + 416
  (SQ ⟶ SP ⟶ P ⟶ (Q ⟶ P ⟶ .prop), w!"\\operatorname{smulAntidiagonal}", w!"Leanify.Types.smulAntidiagonalRelOf", [cls 4 Q, clsOver 178 Q]),  -- C0 + 417
  (SQ ⟶ SP ⟶ P ⟶ (Q ⟶ P ⟶ .prop), w!"\\operatorname{vaddAntidiagonal}", w!"Leanify.Types.vaddAntidiagonalRelOf", [cls 167 Q, clsOver (SegB1.K0 + 54) Q]),  -- C0 + 418
  ((P ⟶ P) ⟶ PQ ⟶ .real ⟶ P ⟶ Q, w!"\\operatorname{birkhoffAverage}", w!"Leanify.Types.birkhoffAverageOf", [cls 24 Q, clsR 35 Q]),  -- C0 + 419
  (.prop, w!"\\operatorname{LieModule}", w!"Leanify.Types.LieModuleOf", [cls 11 (.par 2), cls 96 Q, clsOver 97 (.par 2) Q, cls 24, clsOver 35 (.par 2), clsOver (SegB1.K0 + 55) Q]),  -- C0 + 420
  (.prop, w!"\\operatorname{IsTriangularizable}", w!"Leanify.Types.LieModuleIsTriangularizableOf", [cls 11 (.par 2), cls 96 Q, clsOver 97 (.par 2) Q, cls 24, clsOver 35 (.par 2), clsOver (SegB1.K0 + 55) Q]),  -- C0 + 421
  (.prop, w!"\\operatorname{LinearWeights}", w!"Leanify.Types.LieModuleLinearWeightsOf", [cls 11 (.par 2), cls 96 Q, clsOver 97 (.par 2) Q, cls 24, clsOver 35 (.par 2), clsOver (SegB1.K0 + 55) Q]),  -- C0 + 422
  (.prop, w!"\\operatorname{IsFaithful}", w!"Leanify.Types.LieModuleIsFaithfulOf", [cls 11 (.par 2), cls 96 Q, clsOver 97 (.par 2) Q, cls 24, clsOver 35 (.par 2), clsOver (SegB1.K0 + 55) Q]),  -- C0 + 423
  (.prop, w!"\\operatorname{IsIrreducible}", w!"Leanify.Types.LieModuleIsIrreducibleOf", [cls 11 (.par 2), cls 96 Q, cls 24, clsOver 35 (.par 2), clsOver (SegB1.K0 + 55) Q]),  -- C0 + 424
  (.real, w!"\\operatorname{rank}", w!"Leanify.Types.lieModuleRankOf", [cls 11 (.par 2), cls 96 Q, clsOver 97 (.par 2) Q, cls 24, clsOver 35 (.par 2), clsOver (SegB1.K0 + 55) Q]),  -- C0 + 425
  (Q ⟶ .prop, w!"\\operatorname{IsRegular}", w!"Leanify.Types.LieModuleIsRegularOf", [cls 11 (.par 2), cls 96 Q, clsOver 97 (.par 2) Q, cls 24, clsOver 35 (.par 2), clsOver (SegB1.K0 + 55) Q]),  -- C0 + 426
  (Q ⟶ Q ⟶ Q ⟶ P ⟶ .par 2 ⟶ .prop, w!"\\operatorname{HasPrimitiveVectorWith}", w!"Leanify.Types.HasPrimitiveVectorWithOf", [cls 11 (.par 2), cls 96 Q, cls 24, clsOver 35 (.par 2), clsOver (SegB1.K0 + 55) Q]),  -- C0 + 427
  (.prop, w!"\\operatorname{IsLieTower}", w!"Leanify.Types.IsLieTowerOf", [cls 96 (.par 2), cls 96 Q, clsOver (SegB1.K0 + 55) (.par 2) Q, cls 24, clsOver (SegB1.K0 + 55) (.par 2), clsOver (SegB1.K0 + 55) Q]),  -- C0 + 428
  (.prop, w!"\\operatorname{IsGaloisGroup}", w!"Leanify.Types.IsGaloisGroupOf", [cls 11 (.par 2), cls 4 Q, cls 10, clsOver 37 (.par 2), clsOver (K0 + 58) Q]),  -- C0 + 429
  (.prop, w!"\\operatorname{IsInvariant}", w!"Leanify.Types.AlgebraIsInvariantOf", [cls 11 (.par 2), cls 4 Q, cls 10, clsOver 37 (.par 2), clsOver (K0 + 58) Q]),  -- C0 + 430
  ((.real ⟶ .real) ⟶ P ⟶ P, w!"\\operatorname{cfc}", w!"Leanify.Types.cfcRealOf", [cls 10, cls 93, cls 13, clsOver 37 .real, clsR (K0 + 64)]),  -- C0 + 431
  ((.real ⟶ .real) ⟶ P ⟶ P, w!"\\operatorname{cfc_n}", w!"Leanify.Types.cfcnRealOf", [cls (SegF3.K0 + 1), clsR (K0 + 68)]),  -- C0 + 432
  (.real ⟶ .prop, w!"\\operatorname{IsMultiplyPreprimitive}", w!"Leanify.Types.MultiplyPreprimitiveOf", [cls 4 Q, clsOver 178 Q]),  -- C0 + 433
  (.real ⟶ .prop, w!"\\operatorname{IsMultiplyPreprimitive}", w!"Leanify.Types.AddMultiplyPreprimitiveOf", [cls 168 Q, clsOver (SegB1.K0 + 54) Q]),  -- C0 + 434
  ((P ⟶ (Q ⟶ .par 2)) ⟶ .prop, w!"\\operatorname{IsBoundedBilinearMap}", w!"Leanify.Types.IsBoundedBilinearFamOf", [cls 26, clsR 27, cls 26 Q, clsR 27 Q, cls 26 (.par 2), clsR 27 (.par 2)]),  -- C0 + 435
  ((P ⟶ (Q ⟶ Q)) ⟶ SQ ⟶ .prop, w!"\\operatorname{IsInvariant}", w!"Leanify.Types.IsInvariantFamOf", []),  -- C0 + 436
  ((P ⟶ (Q ⟶ Q)) ⟶ SQ ⟶ .prop, w!"\\operatorname{IsForwardInvariant}", w!"Leanify.Types.IsForwardInvariantFamOf", [cls 32, cls 7]),  -- C0 + 437
  ((.real ⟶ Q) ⟶ P ⟶ P, w!"\\operatorname{ofScalarsSum}", w!"Leanify.Types.ofScalarsSumOf", [cls 39 Q, cls 91, clsOver 92 Q]),  -- C0 + 438
  (P ⟶ .prop, w!"\\operatorname{SpectrumRestricts}", w!"Leanify.Types.SpectrumRestrictsRealOf", [cls 91, clsOver 92 C]),  -- C0 + 439
  (P ⟶ .prop, w!"\\operatorname{QuasispectrumRestricts}", w!"Leanify.Types.QuasispectrumRestrictsRealOf", [cls 91, clsOver 92 C]),  -- C0 + 440
  (P ⟶ P ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{IsCHSHTuple}", w!"Leanify.Types.IsCHSHTupleOf", [cls 3, cls (SegB1.K0 + 51)]),  -- C0 + 441
  (RP ⟶ P ⟶ P ⟶ P ⟶ P ⟶ .prop, w!"\\operatorname{IsCorner}", w!"Leanify.Types.IsCornerRelOf", [cls 169]),  -- C0 + 442
  (GR ⟶ .real ⟶ .real ⟶ .real ⟶ .real ⟶ .prop, w!"\\operatorname{IsSRGWith}", w!"Leanify.Types.IsSRGWithOf", [cls 21]),  -- C0 + 443
  (.real ⟶ .prop, w!"\\operatorname{NonemptyDiffeomorphSphere}", w!"Leanify.Types.NonemptyDiffeomorphSphereOf", [cls 13]),  -- C0 + 444
  (GR ⟶ (GR ⟶ .prop) ⟶ .real ⟶ .prop, w!"\\operatorname{DeleteFar}", w!"Leanify.Types.DeleteFarOf", [cls 21]),  -- C0 + 445
  (PQ ⟶ P ⟶ P ⟶ .real, w!"\\operatorname{gram}", w!"Leanify.Types.gramEntryOf", [cls 26 Q, clsR 28 Q]),  -- C0 + 446
  (P ⟶ (P ⟶ P), w!"\\operatorname{xor}", w!"Leanify.Types.xorPermOf", [cls 7, cls (K0 + 80), cls (K0 + 81)]),  -- C0 + 447
  (.prop, w!"\\operatorname{HasConicalLimitsOfShape}", w!"Leanify.Types.HasConicalLimitsOfShapeOf", [cls (SegA4.K0 + 3), cls (SegA4.K0 + 3) Q, cls (SegA4.K0 + 3) (.par 2), cls (SegA4.K0 + 7) (.par 2), clsOver (16 + K0) (.par 2)]),  -- C0 + 448
  (.prop, w!"\\operatorname{LieRinehartAlgebra}", w!"Leanify.Types.LieRinehartAlgebraOf", [cls 11 (.par 2), cls 11 Q, clsOver 37 (.par 2) Q, cls 96, clsOver 97 (.par 2), clsOver 35 Q, clsOver (K0 + 82) Q])  -- C0 + 449
]
def table : List (Ty × Codes × Codes × List Ty) := table1 ++ table2 ++ table3 ++ table4 ++ table5
-- «SegA: nouns of types»
def kinds : List Noun := [
  kindOf phrase!"real topological star algebra" phrase!"real topological star algebras" [cls 10, cls 93, cls 13, clsOver 37 .real] "a star ring with a topology that is an algebra over the real numbers (Mathlib `Ring`, `StarRing`, `TopologicalSpace`, `Algebra ℝ`)",
  kindOf phrase!"real metric star algebra" phrase!"real metric star algebras" [cls 10, cls 93, cls 15, clsOver 37 .real] "a star ring with a distance that is an algebra over the real numbers (Mathlib `Ring`, `StarRing`, `MetricSpace`, `Algebra ℝ`)",
  kindOver phrase!"central two-sided action set" phrase!"central two-sided action sets" [clsOver 178 Q, clsOver (K0 + 72) Q, clsOver (K0 + 73) Q] "over a group `G` of the article: a set with an action of `G` and an action of its opposite (a right action) that agree, `op g • x = g • x` (Mathlib `MulAction G X`, `MulAction Gᵐᵒᵖ X`, `IsCentralScalar G X`)",
  kindOver phrase!"central two-sided additive action set" phrase!"central two-sided additive action sets" [clsOver (SegB1.K0 + 54) Q, clsOver (K0 + 74) Q, clsOver (K0 + 75) Q] "over an additive monoid `G` of the article: a set with an additive action of `G` and one of its opposite that agree, `op g +ᵥ x = g +ᵥ x` (Mathlib `AddAction G X`, `AddAction Gᵃᵒᵖ X`, `IsCentralVAdd G X`)",
  kindOver phrase!"hilbert module" phrase!"hilbert modules" [cls 24, cls (K0 + 76), cls 25, clsOver 35 Q, clsOver (K0 + 77) Q] "over a unital C*-algebra `A` of the article with a partial order: a complex vector space that is a module over `A`, with a norm and an `A`-valued inner product that is linear in the second argument, positive definite and hermitian, the norm being `√‖⟪x, x⟫‖` (Mathlib `CStarModule A E`)",
  kind phrase!"magma with associative positive powers" phrase!"magmas with associative positive powers" [0, K0 + 78, K0 + 79] "a type with a multiplication and powers by the positive natural numbers with `x ^ (k + n) = x ^ k * x ^ n` and `x ^ 1 = x` (Mathlib `Mul`, `Pow M ℕ+`, `PNatPowAssoc`)",
  kind phrase!"lawful xor set" phrase!"lawful xor sets" [7, K0 + 80, K0 + 81] "a type with a zero and an operation `^^^` that is associative and commutative with `a ^^^ a = 0` and `a ^^^ 0 = a` (Mathlib `XorOp`, `Zero`, `LawfulXor`)",
  kindOver phrase!"lie-rinehart ring" phrase!"lie-rinehart rings" [cls 96, clsOver 35 Q, clsOver (K0 + 82) Q, clsOver (K0 + 83) Q] "over a commutative ring `A` of the article: a Lie ring `L` that is a module over `A` and acts on `A` (`A` is a Lie ring module over `L`), with `⁅a • x, b⁆ = a * ⁅x, b⁆` and the Leibniz rules `⁅x, a * b⁆ = a • ⁅x, b⁆ + ⁅x, a⁆ * b`, `⁅x, a • y⁆ = a • ⁅x, y⁆ + ⁅x, a⁆ • y` (Mathlib `LieRinehartRing A L`)",
  kindOver phrase!"real reproducing kernel space" phrase!"real reproducing kernel spaces" [cls 26, clsR 28, clsOver (K0 + 84) Q] "over a set `X` of the article: a real inner product space with a continuous linear injection into the real functions on `X`, so that the evaluations at the points are continuous (Mathlib `RKHS ℝ H X ℝ`, the class at real scalars and real values)",
  kindOver phrase!"left-cancellative additive action set" phrase!"left-cancellative additive action sets" [clsOver (SegB1.K0 + 54) Q, clsOver (K0 + 50) Q] "over an additive monoid `G` of the article: `g +ᵥ x = g +ᵥ y` only for `x = y` (Mathlib `IsLeftCancelVAdd G X`)",
  kindOver phrase!"cancellative additive action set" phrase!"cancellative additive action sets" [clsOver (SegB1.K0 + 54) Q, clsOver (K0 + 51) Q] "over an additive monoid `G` of the article: `g +ᵥ x = g +ᵥ y` only for `x = y`, and `g +ᵥ x = h +ᵥ x` only for `g = h` (Mathlib `IsCancelVAdd G X`)",
  kindOver phrase!"semigroup act" phrase!"semigroup acts" [clsOver (K0 + 52) Q] "over a semigroup `S` of the article: a set with an action `s • x` of `S`, `(s t) • x = s • (t • x)` (Mathlib `SemigroupAction S X`)",
  kindOver phrase!"additive semigroup act" phrase!"additive semigroup acts" [clsOver (K0 + 53) Q] "over an additive semigroup `S` of the article: a set with an action `s +ᵥ x` of `S`, `(s + t) +ᵥ x = s +ᵥ (t +ᵥ x)` (Mathlib `AddSemigroupAction S X`)",
  kindOver phrase!"act with zero" phrase!"acts with zero" [cls 7, clsOver (K0 + 54) Q] "over a monoid with zero `M` of the article: a set with a zero and an action of `M` with `m • 0 = 0` and `0 • x = 0` (Mathlib `MulActionWithZero M X`)",
  kindOver phrase!"distributively translation-acted additive monoid" phrase!"distributively translation-acted additive monoids" [cls 167, clsOver (K0 + 55) Q] "over an additive monoid `M` of the article: an additive monoid with an additive action of `M` that fixes `0` and distributes over sums (Mathlib `AddDistribAddAction M N`)",
  kindOver phrase!"ordered additive action set" phrase!"ordered additive action sets" [cls 33, clsOver (SegB1.K0 + 54) Q, clsOver (K0 + 56) Q] "over an ordered additive monoid `G` of the article: a partially ordered set with an additive action of `G` that is monotone in both arguments (Mathlib `IsOrderedVAdd G X`)",
  kindOver phrase!"ordered cancellative action set" phrase!"ordered cancellative action sets" [cls 33, clsOver 178 Q, clsOver (K0 + 57) Q] "over a group `G` of the article with an order: a partially ordered set with an action of `G` that is monotone in both arguments and reflects the order in both (Mathlib `IsOrderedCancelSMul G X`)",
  kindOver phrase!"commutative action ring" phrase!"commutative action rings" [cls 11, clsOver (K0 + 58) Q] "over a monoid or group `G` of the article: a commutative ring on which `G` acts by ring endomorphisms (Mathlib `MulSemiringAction G R`)",
  kindOver phrase!"incidence line set" phrase!"incidence line sets" [clsOver (K0 + 59) Q] "over a set `P` of points of the article: a set of lines with an incidence `p ∈ l` of a point and a line (Mathlib `Membership P L`)",
  kindOver phrase!"nondegenerate incidence line set" phrase!"nondegenerate incidence line sets" [clsOver (K0 + 59) Q, clsOver (K0 + 60) Q] "over a set `P` of points of the article: every line misses a point, every point is off a line, and two points lie on at most one common line (Mathlib `Configuration.Nondegenerate P L`)",
  kindOver phrase!"incidence line set with intersection points" phrase!"incidence line sets with intersection points" [clsOver (K0 + 59) Q, clsOver (K0 + 61) Q] "over a set `P` of points of the article: nondegenerate, with a chosen common point of every two different lines (Mathlib `Configuration.HasPoints P L`)",
  kindOver phrase!"incidence line set with joining lines" phrase!"incidence line sets with joining lines" [clsOver (K0 + 59) Q, clsOver (K0 + 62) Q] "over a set `P` of points of the article: nondegenerate, with a chosen line through every two different points (Mathlib `Configuration.HasLines P L`)",
  kindOver phrase!"projective-plane line set" phrase!"projective-plane line sets" [clsOver (K0 + 59) Q, clsOver (K0 + 63) Q] "over a set `P` of points of the article: the lines of a projective plane on `P`: two lines meet, two points are joined, and three points and lines in general position exist (Mathlib `Configuration.ProjectivePlane P L`)",
  kindOver phrase!"normed-group module" phrase!"normed-group modules" [cls 26, clsOver 35 Q] "over a ring `R` of the article: a normed group with a module structure over `R` (Mathlib `NormedAddCommGroup X`, `Module R X`)",
  kind phrase!"locally finite ordered ring" phrase!"locally finite ordered rings" [10, 33, 107, 201] "a ring with a partial order that its operations respect and whose intervals `[a, b]` are finite, as the integers (Mathlib `Ring`, `PartialOrder`, `IsStrictOrderedRing`, `LocallyFiniteOrder`)",
  kindOver phrase!"measurable additive action set" phrase!"measurable additive action sets" [cls 85, clsOver (SegB1.K0 + 54) Q, clsOver (K0 + 40) Q] "over a measurable additive group or monoid `M` of the article: a measurable space with an additive action of `M` for which `x ↦ c +ᵥ x` is measurable for every `c` and `c ↦ c +ᵥ x` for every `x` (Mathlib `MeasurableVAdd M X`)",
  kindOver phrase!"jointly measurable additive action set" phrase!"jointly measurable additive action sets" [cls 85, clsOver (SegB1.K0 + 54) Q, clsOver (K0 + 41) Q] "over a measurable additive group or monoid `M` of the article: a measurable space with an additive action of `M` for which `(c, x) ↦ c +ᵥ x` is measurable (Mathlib `MeasurableVAdd₂ M X`)",
  kind phrase!"valuative-topology ring" phrase!"valuative-topology rings" [11, SegD3.K0 + 0, 13, K0 + 43] "a commutative ring with a valuative relation and a topology in which the neighbourhoods of a point are given by the valuative relation: the sets that contain all `x + z` with `z` of valuation less than some unit of the value group (Mathlib `IsValuativeTopology`)",
  kind phrase!"nonarchimedean local field" phrase!"nonarchimedean local fields" [12, SegD3.K0 + 0, 13, K0 + 44] "a field with a valuative relation and a topology that is the valuative topology, locally compact, the valuative relation nontrivial (Mathlib `IsNonarchimedeanLocalField`)",
  kindOver phrase!"acted additive abelian group" phrase!"acted additive abelian groups" [cls 24, clsOver 178 Q] "over a group `G` of the article: an additive abelian group with an action `g • a` of `G` (Mathlib `AddCommGroup A`, `MulAction G A`); for a `G`-module the action is by additive maps, which the low-degree cocycle conditions do not ask for",
  kindOver phrase!"acted abelian group" phrase!"acted abelian groups" [cls 5, clsOver 178 Q] "over a group `G` of the article: an abelian group, written multiplicatively, with an action `g • a` of `G` (Mathlib `CommGroup M`, `MulAction G M`)",
  kind phrase!"normalized euclidean domain" phrase!"normalized euclidean domains" [59, SegB2.K0 + 3] "a euclidean domain with a choice of a normal associate of each element (Mathlib `EuclideanDomain`, `NormalizationMonoid`)",
  kindOver phrase!"valued ring" phrase!"valued rings" [cls 10, clsOver (K0 + 46) Q] "over a linearly ordered commutative group with zero `Γ₀` of the article: a ring with a valuation into `Γ₀` and the uniform structure that the valuation gives, in which the sets `{x | v x < γ}` are a basis of the neighbourhoods of `0` (Mathlib `Valued R Γ₀`)",
  kindOver phrase!"normed module" phrase!"normed modules" [cls 26, clsOver 35 Q, clsOver (K0 + 47) Q] "over a normed ring `R` of the article: a normed group that is a module over `R` with `‖r • x‖ ≤ ‖r‖ ‖x‖`, stated for the distances (Mathlib `NormedAddCommGroup M`, `Module R M`, `IsBoundedSMul R M`)",
  kindOver phrase!"translation-acted additive monoid" phrase!"translation-acted additive monoids" [cls 167, clsOver (SegB1.K0 + 54) Q] "over an additive monoid `M` of the article: an additive monoid with an additive action `m +ᵥ n` of `M` (Mathlib `AddMonoid N`, `AddAction M N`)",
  kind phrase!"primcodable set" phrase!"primcodable sets" [K0 + 17] "a type with an encoding of its elements by natural numbers whose decoding is primitive recursive (Mathlib `Primcodable`)",
  kind phrase!"bicategory" phrase!"bicategories" [K0 + 10] "objects, 1-morphisms between two objects that are the objects of a category, and composition that is associative and unital up to coherent isomorphism (Mathlib `CategoryTheory.Bicategory`)",
  kindOver phrase!"left-acted category" phrase!"left-acted categories" [cls (SegA4.K0 + 3), clsOver (K0 + 14) Q] "over a monoidal category `V` of the article: a category with a left action `c ⊙ d` of the monoidal category, associative and unital up to coherent isomorphism (Mathlib `CategoryTheory.MonoidalCategory.MonoidalLeftAction`)",
  kindOver phrase!"right-acted category" phrase!"right-acted categories" [cls (SegA4.K0 + 3), clsOver (K0 + 15) Q] "over a monoidal category `V` of the article: a category with a right action of the monoidal category, associative and unital up to coherent isomorphism (Mathlib `CategoryTheory.MonoidalCategory.MonoidalRightAction`)",
  kindOver phrase!"enriched ordinary category" phrase!"enriched ordinary categories" [cls (SegA4.K0 + 3), clsOver (K0 + 16) Q] "over a monoidal category `V` of the article: a category with an enrichment in the monoidal category whose underlying category it is (Mathlib `CategoryTheory.EnrichedOrdinaryCategory`)",
  kindOf phrase!"real convex space" phrase!"real convex spaces" [clsR (K0 + 8)] "a type with convex combinations of its points with real weights, by families of weights of finite support (Mathlib `Convexity.ConvexSpace ℝ X`)",
  kindOf phrase!"real convex metric space" phrase!"real convex metric spaces" [clsR (K0 + 8), cls 15, cls (K0 + 9)] "a real convex space with a distance that is convex: the distance of two convex combinations with the same weights is at most the combination of the distances (Mathlib `Convexity.IsConvexDist`)",
  kindOver phrase!"charted space" phrase!"charted spaces" [cls 13, clsOver (K0 + 0) Q] "over a topological space `H` of the article, the model space: a topological space with an atlas of charts into `H` (Mathlib `ChartedSpace H M`)",
  kind phrase!"quiver" phrase!"quivers" [K0 + 1] "a type of vertices with a type of arrows between every two (Mathlib `Quiver`)"
]
-- «SegA: modifiers of nouns of types»
def kindMods : List Modifier := [
  { phrase := phrase!"with selfadjoint functional calculus", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsR (K0 + 64))),
    doc := "of a real topological star algebra: every self-adjoint element `a` has a continuous functional calculus over the real numbers, a continuous injective star homomorphism from the continuous real functions on its spectrum that takes the identity to `a` (Mathlib `ContinuousFunctionalCalculus ℝ A IsSelfAdjoint`, the class at its standard predicate over `ℝ`)" },
  { phrase := phrase!"with isometric selfadjoint functional calculus", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsR (K0 + 65))),
    doc := "of a real metric star algebra: it has the continuous functional calculus of the self-adjoint elements, and the calculus of each is an isometry (Mathlib `IsometricContinuousFunctionalCalculus ℝ A IsSelfAdjoint`)" },
  { phrase := phrase!"with embedding selfadjoint functional calculus", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsR (K0 + 66))),
    doc := "of a real topological star algebra: it has the continuous functional calculus of the self-adjoint elements, and the calculus of each is a closed embedding (Mathlib `ClosedEmbeddingContinuousFunctionalCalculus ℝ A IsSelfAdjoint`)" },
  { phrase := phrase!"with unique functional calculus homomorphisms", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsR (K0 + 67))),
    doc := "of a real topological star algebra: two continuous star homomorphisms from the continuous real functions on a compact set of real numbers that agree at the identity are equal (Mathlib `ContinuousMap.UniqueHom ℝ A`)" },
  { phrase := phrase!"with selfadjoint nonunital functional calculus", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsR (K0 + 68))),
    doc := "of a non-unital C*-algebra: every self-adjoint element has a non-unital continuous functional calculus over the real numbers, from the continuous real functions on its quasispectrum that vanish at `0` (Mathlib `NonUnitalContinuousFunctionalCalculus ℝ A IsSelfAdjoint`)" },
  { phrase := phrase!"with isometric selfadjoint nonunital functional calculus", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsR (K0 + 69))),
    doc := "of a non-unital C*-algebra: the non-unital calculus of each self-adjoint element is an isometry (Mathlib `NonUnitalIsometricContinuousFunctionalCalculus ℝ A IsSelfAdjoint`)" },
  { phrase := phrase!"with embedding selfadjoint nonunital functional calculus", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsR (K0 + 70))),
    doc := "of a non-unital C*-algebra: the non-unital calculus of each self-adjoint element is a closed embedding (Mathlib `NonUnitalClosedEmbeddingContinuousFunctionalCalculus ℝ A IsSelfAdjoint`)" },
  { phrase := phrase!"with unique nonunital functional calculus homomorphisms", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsR (K0 + 71))),
    doc := "of a non-unital C*-algebra: two continuous non-unital star homomorphisms from the continuous real functions vanishing at `0` on a compact set that agree at the identity are equal (Mathlib `ContinuousMapZero.UniqueHom ℝ A`)" },
  kindNum phrase!"multiply pretransitive of degree $v$" (.app (.constAt (C0 + 23) [P, Q]) (.loc 1))
    "of a set with an action of a group `G` of the article and a number `n`: the group acts transitively on the injective `n`-tuples of points (Mathlib `MulAction.IsMultiplyPretransitive G α n`)",
  kindNum phrase!"multiply preprimitive of degree $v$" (.app (.constAt (C0 + 433) [P, Q]) (.loc 1))
    "of a set with an action of a group `G` of the article and a number `n`: the action is `n`-pretransitive, and the subgroup fixing a set of `n - 1` points acts preprimitively on the rest (Mathlib `MulAction.IsMultiplyPreprimitive G α n`)",
  kindNum phrase!"additively multiply preprimitive of degree $v$" (.app (.constAt (C0 + 434) [P, Q]) (.loc 1))
    "of a set with an additive action of an additive group `G` of the article and a number `n`: the action is `n`-pretransitive, and the subgroup fixing a set of `n - 1` points acts preprimitively on the rest (Mathlib `AddAction.IsMultiplyPreprimitive G α n`)",
  kindNum phrase!"smoothly recognized as a homotopy sphere of dimension $v$" (.app (.constAt (C0 + 444) [P]) (.loc 1))
    "of a topological space and a number `n`: with every structure of a smooth manifold of dimension `n` with which it is homotopy equivalent to the `n`-sphere, it is diffeomorphic to the `n`-sphere (Mathlib `ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere`)",
  { phrase := phrase!"with a partial order", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls 33)),
    doc := "of a type with other structure: it has a partial order too, of which nothing is asked (Mathlib `PartialOrder`)" },
  kindRel phrase!"conically complete for the shape $v$" (C0 + 448) "of an enriched ordinary category over a monoidal category `V` and a category `J`: every diagram of shape `J` has a conical limit (Mathlib `CategoryTheory.Enriched.HasConicalLimitsOfShape J V C`)" true,
  kindRel phrase!"lie-rinehart-linear through $v$" (C0 + 449) "of a Lie algebra `L` over a commutative ring `R` that is a Lie-Rinehart ring over a commutative algebra `A` over `R`, said of `L` about `A`: `L` is a Lie-Rinehart ring over `A`, the scalars of `R` act on `L` through `A`, and the action of `L` on `A` is `R`-linear (Mathlib `LieRinehartRing A L` and `LieRinehartAlgebra R A L`)" true,
  { phrase := phrase!"countably generated up to countability of $v$", prenominal := false, ty := .kind 0,
    pred := .lam (.kind 1) .tt (.lam (.kind 0) .tt (.app (.constAt (C0 + 321) [P, Q]) (.lam Q .tt .tt))),
    doc := "of a measurable space, said of it about another set: the set is countable or the measurable space is countably generated (Mathlib `MeasurableSpace.CountableOrCountablyGenerated α β`, said of `β` about `α`)" },
  kindRel phrase!"bracket-linear under $v$" (C0 + 420) "of a module `M` over a commutative ring `R` that is a Lie ring module over a Lie algebra `L` over `R`, said of `M` about `L`: the bracket is linear over `R` in both arguments, `⁅t • x, m⁆ = t • ⁅x, m⁆` and `⁅x, t • m⁆ = t • ⁅x, m⁆` (Mathlib `LieModule R L M`)" true,
  kindRel phrase!"lie-triangularizable under $v$" (C0 + 421) "`Lie-triangularizable`, of a module `M` over a commutative ring `R` that is a Lie ring module over a Lie algebra `L` over `R`, said of `M` about `L`: the bracket is linear over `R` and the generalized eigenspaces of every `⁅x, ·⁆` span `M` (Mathlib `LieModule.IsTriangularizable R L M`, with `LieModule R L M`)" true,
  kindRel phrase!"of linear weights under $v$" (C0 + 422) "of a module `M` over a commutative ring `R` that is a Lie ring module over a nilpotent Lie algebra `L` over `R`, said of `M` about `L`: the bracket is linear over `R`, `L` is nilpotent and every weight of `M` with a nonzero weight space is a linear map `L → R` (Mathlib `LieModule.LinearWeights R L M`, with `LieModule R L M` and `LieRing.IsNilpotent L`)" true,
  kindRel phrase!"lie-faithful under $v$" (C0 + 423) "`Lie-faithful`, of a module `M` over a commutative ring `R` that is a Lie ring module over a Lie algebra `L` over `R`, said of `M` about `L`: the bracket is linear over `R` and `x ↦ ⁅x, ·⁆` is injective (Mathlib `LieModule.IsFaithful R L M`, with `LieModule R L M`)" true,
  kindRel phrase!"lie-irreducible under $v$" (C0 + 424) "`Lie-irreducible`, of a module `M` over a commutative ring `R` that is a Lie ring module over a Lie ring `L`, said of `M` about `L`: its lattice of Lie submodules has exactly the two elements `0` and `M` (Mathlib `LieModule.IsIrreducible R L M`)" true,
  kindRel phrase!"of leibniz brackets through $v$" (C0 + 428) "of a Lie ring module `M` over two Lie rings `K` and `L`, where `L` is a Lie ring module over `K` too, said of `M` about `L`: the Leibniz rule `⁅x, ⁅y, m⁆⁆ = ⁅⁅x, y⁆, m⁆ + ⁅y, ⁅x, m⁆⁆` for `x` in `K`, `y` in `L` and `m` in `M` (Mathlib `IsLieTower K L M`; Mathlib has it for any three types with brackets)" true,
  kindRel phrase!"of galois group $v$" (C0 + 429) "of a ring `B` that is an algebra over a commutative ring `A` and on which a group `G` acts by ring endomorphisms, said of `B` about `G`: the action is faithful, commutes with the scalars of `A`, and every element of `B` that `G` fixes is the image of an element of `A` (Mathlib `IsGaloisGroup G A B`)" true,
  kindRel phrase!"of base invariants under $v$" (C0 + 430) "of a ring `B` that is an algebra over a commutative ring `A` and on which a group `G` acts by ring endomorphisms, said of `B` about `G`: every element of `B` that every element of `G` fixes is the image of an element of `A` (Mathlib `Algebra.IsInvariant A B G`)" true,
  { phrase := phrase!"finitely generated as a field", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 49))),
    doc := "of a field: generated as a field by finitely many elements, that is, finitely generated over its prime field (Mathlib `Field.FG`)" },
  { phrase := phrase!"sup-finite-compact", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 38))),
    doc := "of a complete lattice: every subset has a finite subset with the same supremum (Mathlib `IsSupFiniteCompact`)" },
  { phrase := phrase!"sup-closed-compact", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 39))),
    doc := "of a complete lattice: every nonempty subset that is closed under joins contains its supremum (Mathlib `IsSupClosedCompact`)" },
  { phrase := phrase!"with measurable powers", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 42))),
    doc := "of a monoid with a sigma-algebra: `(x, n) ↦ x ^ n` is measurable on the pairs of an element and a natural number (Mathlib `MeasurablePow M ℕ`; Mathlib has the class for any type of exponents with a power)" },
  { phrase := phrase!"locally-isomorphic", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 45) Q)),
    doc := "of a commutative algebra `S` over a commutative ring `R`: a local isomorphism, every prime of `S` has a basic open neighbourhood `D(g)` for which `R → S_g` is a standard open immersion (Mathlib `Algebra.IsLocalIso R S`)" },
  kindRel phrase!"locally-compact-paired to $v$" (C0 + 353) "of two topological spaces `X` and `Y`, said of `X` about `Y`: for a continuous map `f` from `X` to `Y` and a neighbourhood `s` of `f x` there is a compact neighbourhood of `x` that `f` maps into `s`; so for `X` locally compact, or `X` weakly locally compact and `Y` regular (Mathlib `LocallyCompactPair X Y`)",
  { phrase := phrase!"with unit-power factorization", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 48))),
    doc := "of a commutative ring: some irreducible element `p` has every nonzero element associated to a power of `p`; for a domain this says that it is a discrete valuation ring (Mathlib `IsDiscreteValuationRing.HasUnitMulPowIrreducibleFactorization`)" },
  { phrase := phrase!"pretriangulated", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 22))),
    doc := "of a preadditive category with zero object: with an additive shift by the integers and a class of distinguished triangles that satisfy the axioms TR1 to TR3 (Mathlib `CategoryTheory.Pretriangulated`, with `HasShift C ℤ` and the additivity of the shift)" },
  { phrase := phrase!"triangulated", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 23))),
    doc := "of a preadditive category with zero object: pretriangulated, with the octahedron axiom (Mathlib `CategoryTheory.IsTriangulated`)" },
  { phrase := phrase!"concrete", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 24))),
    doc := "of a category: every object has an underlying type and every morphism is a bundled map of the underlying types, faithfully (Mathlib `CategoryTheory.ConcreteCategory`, with the types of maps and the underlying types in `Type`)" },
  { phrase := phrase!"with surjective-injective factorisations", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 25))),
    doc := "of a concrete category: every morphism is a surjective map followed by an injective one (Mathlib `CategoryTheory.ConcreteCategory.HasSurjectiveInjectiveFactorization`)" },
  { phrase := phrase!"with functorial surjective-injective factorisations", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 26))),
    doc := "of a concrete category: every morphism is, functorially, a surjective map followed by an injective one (Mathlib `CategoryTheory.ConcreteCategory.HasFunctorialSurjectiveInjectiveFactorization`)" },
  kindRel phrase!"with a forgetful functor to $v$" (C0 + 226) "of two concrete categories: a functor from the first to the second that commutes with the forgetful functors to types; some such functor exists (Mathlib `Nonempty (CategoryTheory.HasForget₂ C D)`)",
  { phrase := phrase!"with chosen loops", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 27))),
    doc := "of a quiver: a chosen arrow from every vertex to itself, a reflexive quiver (Mathlib `CategoryTheory.ReflQuiver`)" },
  kindRel phrase!"with exact colimits of shape $v$" (C0 + 237) "of a category and a category of indices: colimits of that shape exist and commute with finite limits (Mathlib `∃ _ : CategoryTheory.Limits.HasColimitsOfShape J C, CategoryTheory.HasExactColimitsOfShape J C`)",
  kindRel phrase!"with exact limits of shape $v$" (C0 + 238) "of a category and a category of indices: limits of that shape exist and commute with finite colimits (Mathlib `∃ _ : CategoryTheory.Limits.HasLimitsOfShape J C, CategoryTheory.HasExactLimitsOfShape J C`)",
  kindRel phrase!"with ends of shape $v$" (C0 + 239) "of a category and a category of indices: every functor `Jᵒᵖ ⥤ J ⥤ C` has an end; a choice of ends exists (Mathlib `Nonempty (CategoryTheory.Limits.ChosenEndsOfShape J C)`)",
  kindRel phrase!"with coends of shape $v$" (C0 + 240) "of a category and a category of indices: every functor `Jᵒᵖ ⥤ J ⥤ C` has a coend; a choice of coends exists (Mathlib `Nonempty (CategoryTheory.Limits.ChosenCoendsOfShape J C)`)",
  { phrase := phrase!"free", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 28))),
    doc := "of a groupoid: a quiver of generating arrows such that every labelling of them by elements of a group extends uniquely to a functor into the group (Mathlib `IsFreeGroupoid`)" },
  { phrase := phrase!"totally disconnected", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 29))),
    doc := "of a groupoid: every morphism is a loop, its source is its target (Mathlib `CategoryTheory.Groupoid.IsTotallyDisconnected`)" },
  { phrase := phrase!"tensor-linear", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 30) Q)),
    doc := "of a linear monoidal category over a semiring `R` with additive tensor product: tensoring is `R`-linear in both factors (Mathlib `CategoryTheory.MonoidalLinear R C`)" },
  { phrase := phrase!"satisfying the ipc property", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 31))),
    doc := "of a category with products and filtered colimits: filtered colimits commute with products (Mathlib `CategoryTheory.Limits.IsIPC`, at the universe of the category)" },
  { phrase := phrase!"with ipc products of shape $v$", prenominal := false, ty := .kind 0,
    pred := .lam (.kind 1) .tt (.lam (.kind 0) .tt (.app (.constAt (C0 + 241) [P, Q]) (.lam Q .tt .tt))),
    doc := "of a category and a set of indices: products of families indexed by it exist, and filtered colimits commute with them (Mathlib `CategoryTheory.Limits.IsIPCOfShape`, at the universe of the category)" },
  { phrase := phrase!"with conical limits", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 32) Q)),
    doc := "of an enriched ordinary category over a monoidal category `V`: every small diagram has a conical limit, a limit that the enriched hom-functors into `V` preserve (Mathlib `CategoryTheory.Enriched.HasConicalLimits`)" },
  { phrase := phrase!"with conical products", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 33) Q)),
    doc := "of an enriched ordinary category over a monoidal category `V`: every small family of objects has a conical product, a limit that the enriched hom-functors into `V` preserve (Mathlib `CategoryTheory.Enriched.HasConicalProducts`)" },
  { phrase := phrase!"with conical terminal object", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 34) Q)),
    doc := "of an enriched ordinary category over a monoidal category `V`: the empty diagram has a conical limit, a limit that the enriched hom-functors into `V` preserve (Mathlib `CategoryTheory.Enriched.HasConicalTerminal`)" },
  { phrase := phrase!"with conical pullbacks", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver (K0 + 35) Q)),
    doc := "of an enriched ordinary category over a monoidal category `V`: every cospan has a conical limit, a limit that the enriched hom-functors into `V` preserve (Mathlib `CategoryTheory.Enriched.HasConicalPullbacks`)" },
  { phrase := phrase!"universally exact", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 36))),
    doc := "of a category: every equivalence relation in it is universally effective (Mathlib `CategoryTheory.IsUniversallyEffectiveEquivalenceRelationCategory`, for every two objects)" },
  { phrase := phrase!"satisfying the right ore condition", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 37))),
    doc := "of a category: every cospan can be completed to a commutative square (Mathlib `CategoryTheory.GrothendieckTopology.RightOreCondition`)" },
  { phrase := phrase!"with finite antidiagonals", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 20))),
    doc := "of a type with an addition: for each element `n` the pairs with sum `n` are finitely many, and the finite set of them is given (Mathlib `Finset.HasAntidiagonal`)" },
  { phrase := phrase!"with finite multiplicative antidiagonals", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 21))),
    doc := "of a type with an multiplication: for each element `n` the pairs with product `n` are finitely many, and the finite set of them is given (Mathlib `Finset.HasMulAntidiagonal`)" },
  kindRel phrase!"of integral closure $v$" (C0 + 200) "of a commutative ring `B` that is an algebra over two commutative rings `A` and `R`, said of `B` about `A`: `A` is the integral closure of `R` in `B`, that is `A → B` is injective and its image is the set of the elements integral over `R` (Mathlib `IsIntegralClosure A R B`)" true,
  kindRel phrase!"normal-closing over $v$" (C0 + 201) "of two extensions `L` and `K` of a field `F`, said of `L` about `K`: `L` is a normal closure of `K` over `F`, that is the minimal polynomials of the elements of `K` split in `L` and `L` is generated by the images of the embeddings of `K` (Mathlib `IsNormalClosure F K L`)" true,
  kindRel phrase!"of commuting translations over $v$" (C0 + 202) "of a set with additive actions of two additive monoids `M` and `N`, said of the set about `M`: the two actions commute, `m +ᵥ (n +ᵥ a) = n +ᵥ (m +ᵥ a)` (Mathlib `VAddCommClass M N α`; Mathlib asks for the two operations `+ᵥ` only)" true,
  kindRel phrase!"of associating translations through $v$" (C0 + 203) "of a set with additive actions of two additive monoids `N` and `M`, where `M` acts on `N` too, said of the set about `N`: `(m +ᵥ n) +ᵥ a = m +ᵥ (n +ᵥ a)` (Mathlib `VAddAssocClass M N α`; Mathlib asks for the three operations `+ᵥ` only)" true,
  { phrase := phrase!"with besicovitch coverings", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 18))),
    doc := "`with Besicovitch coverings`, of a metric space: for some `N` and `τ > 1` it has no satellite configuration of `N + 1` points of parameter `τ`, which gives the Besicovitch covering theorem (Mathlib `HasBesicovitchCovering`)" },
  kindAdj phrase!"strict" (K0 + 11) "of a bicategory: composition of 1-morphisms is strictly associative and unital (Mathlib `CategoryTheory.Bicategory.Strict`)",
  kindAdj phrase!"locally groupoidal" (K0 + 12) "of a bicategory: every 2-morphism is invertible (Mathlib `CategoryTheory.Bicategory.IsLocallyGroupoid`)",
  kindAdj phrase!"locally discrete" (K0 + 13) "of a bicategory: every 2-morphism is an identity (Mathlib `CategoryTheory.Bicategory.IsLocallyDiscrete`)",
  { phrase := phrase!"thin", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 2))),
    doc := "of a quiver: at most one arrow between every two vertices (Mathlib `Quiver.IsThin`)" },
  { phrase := phrase!"with reverse", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 3))),
    doc := "of a quiver: every arrow has a chosen reverse arrow (Mathlib `Quiver.HasReverse`)" },
  { phrase := phrase!"with involutive reverse", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 4))),
    doc := "of a quiver: every arrow has a reverse, and the reverse of the reverse is the arrow (Mathlib `Quiver.HasInvolutiveReverse`)" },
  { phrase := phrase!"arborescent", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 5))),
    doc := "of a quiver: a root with exactly one path to every vertex (Mathlib `Quiver.Arborescence`)" },
  { phrase := phrase!"strongly connected", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 6))),
    doc := "of a quiver: a path between every two vertices (Mathlib `Quiver.IsStronglyConnected`)" },
  { phrase := phrase!"strictly strongly connected", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls (K0 + 7))),
    doc := "of a quiver: a path of positive length between every two vertices (Mathlib `Quiver.IsSStronglyConnected`)" },
  kindNum phrase!"with bijective power map of exponent $v$" (.app (.constAt (C0 + 3) [P]) (.loc 1))
    "of a commutative ring and a number `p`: `x ↦ x ^ p` is bijective (Mathlib `PerfectRing`)",
  kindNum phrase!"without solutions of the Fermat equation of exponent $v$" (.app (.constAt (C0 + 4) [P]) (.loc 1))
    "of a ring and a number `n`: `a ^ n + b ^ n ≠ c ^ n` for all nonzero `a`, `b`, `c` (Mathlib `FermatLastTheoremWith`)",
  kindNum phrase!"with only trivial solutions of the Fermat equation of exponent $v$" (.app (.constAt (C0 + 5) [P]) (.loc 1))
    "of a commutative ring and a number `n`: every solution of `a ^ n + b ^ n = c ^ n` with nonzero terms is a multiple of a solution in units (Mathlib `FermatLastTheoremWith'`)"
]
-- «SegA: nouns»
def nouns : List Noun := [
  mapNoun phrase!"one-cocycle" phrase!"one-cocycles" (kk1 (C0 + 324)) "of a map from a group to an abelian group that the group acts on: `f (g h) = g • f h + f g` (Mathlib `groupCohomology.IsCocycle₁`)",
  mapNoun phrase!"one-coboundary" phrase!"one-coboundaries" (kk1 (C0 + 325)) "of a map from a group to an abelian group that the group acts on: `f g = g • x - x` for some `x` (Mathlib `groupCohomology.IsCoboundary₁`)",
  mapNoun phrase!"multiplicative one-cocycle" phrase!"multiplicative one-cocycles" (kk1 (C0 + 326)) "of a map from a group to an abelian group that the group acts on: `f (g h) = g • f h * f g` (Mathlib `groupCohomology.IsMulCocycle₁`)",
  mapNoun phrase!"multiplicative one-coboundary" phrase!"multiplicative one-coboundaries" (kk1 (C0 + 327)) "of a map from a group to an abelian group that the group acts on: `f g = g • x / x` for some `x` (Mathlib `groupCohomology.IsMulCoboundary₁`)",
  elemNoun phrase!"zero-boundary" phrase!"zero-boundaries" (fun x => kk1 (C0 + 328) x) "of an element of an additive abelian group that a group acts on: a finite sum of elements `g⁻¹ • a - a` (Mathlib `groupHomology.IsBoundary₀`)",
  subsetNoun phrase!"cw complex" phrase!"cw complexes" (k1 (C0 + 342)) "`CW complex`, of a subset of a topological space: it is the union of the closed cells of some family of characteristic maps of the closed balls of `ℝ^n` whose open cells are disjoint, with closure-finiteness and the weak topology; some such structure exists (Mathlib `Nonempty (Topology.CWComplex C)`)",
  elemNoun phrase!"commutative monoid object" phrase!"commutative monoid objects" (fun x => k1 (C0 + 227) x) "of a braided monoidal category: a monoid object whose multiplication is unchanged by the braiding: some such structure on the object exists (Mathlib `∃ _ : CategoryTheory.MonObj X, CategoryTheory.IsCommMonObj X`)",
  elemNoun phrase!"additive commutative monoid object" phrase!"additive commutative monoid objects" (fun x => k1 (C0 + 228) x) "of a braided monoidal category: an additive monoid object whose addition is unchanged by the braiding: some such structure on the object exists (Mathlib `∃ _ : CategoryTheory.AddMonObj X, CategoryTheory.IsCommAddMonObj X`)",
  elemNoun phrase!"commutative comonoid object" phrase!"commutative comonoid objects" (fun x => k1 (C0 + 229) x) "of a braided monoidal category: a comonoid object whose comultiplication is unchanged by the braiding: some such structure on the object exists (Mathlib `∃ _ : CategoryTheory.ComonObj X, CategoryTheory.IsCommComonObj X`)",
  { sing := phrase!"measure", plural := phrase!"measures", ty := cls (K0 + 19), pred := close (lamT (cls (K0 + 19)) (fun _ => tt) fun _ => tt),
    arg := some ([w!"on"], SP, close <| lamT SP (fun _ => tt) fun a => lamT (cls (K0 + 19)) (fun _ => tt) fun _ => allT P fun x => app a x),
    needsArg := true,
    doc := "a measure on a measurable space that a sentence binds, as a variable: `Let $\\mu$ be a measure on $X$` (Mathlib `μ : MeasureTheory.Measure X`)" },
  elemNoun phrase!"monoid object" phrase!"monoid objects" (fun x => k1 (C0 + 25) x) "of a monoidal category: an object with a unit and a multiplication that are unital and associative: some such structure on the object exists (Mathlib `Nonempty (CategoryTheory.MonObj X)`)",
  elemNoun phrase!"additive monoid object" phrase!"additive monoid objects" (fun x => k1 (C0 + 26) x) "of a monoidal category: a monoid object written additively: some such structure on the object exists (Mathlib `Nonempty (CategoryTheory.AddMonObj X)`)",
  elemNoun phrase!"comonoid object" phrase!"comonoid objects" (fun x => k1 (C0 + 27) x) "of a monoidal category: an object with a counit and a comultiplication that are counital and coassociative: some such structure on the object exists (Mathlib `Nonempty (CategoryTheory.ComonObj X)`)",
  elemNoun phrase!"group object" phrase!"group objects" (fun x => k1 (C0 + 28) x) "of a cartesian monoidal category: a monoid object with an inverse: some such structure on the object exists (Mathlib `Nonempty (CategoryTheory.GrpObj X)`)",
  elemNoun phrase!"additive group object" phrase!"additive group objects" (fun x => k1 (C0 + 29) x) "of a cartesian monoidal category: a group object written additively: some such structure on the object exists (Mathlib `Nonempty (CategoryTheory.AddGrpObj X)`)",
  elemNoun phrase!"bimonoid object" phrase!"bimonoid objects" (fun x => k1 (C0 + 30) x) "of a braided monoidal category: a monoid and comonoid object whose structures are compatible: some such structure on the object exists (Mathlib `Nonempty (CategoryTheory.BimonObj X)`)",
  elemNoun phrase!"hopf object" phrase!"hopf objects" (fun x => k1 (C0 + 31) x) "of a braided monoidal category: a bimonoid object with an antipode: some such structure on the object exists (Mathlib `Nonempty (CategoryTheory.HopfObj X)`)",
  elemNoun phrase!"right-dualizable object" phrase!"right-dualizable objects" (fun x => k1 (C0 + 32) x) "of a monoidal category: an object with a right dual: some such structure on the object exists (Mathlib `Nonempty (CategoryTheory.HasRightDual X)`)",
  elemNoun phrase!"left-dualizable object" phrase!"left-dualizable objects" (fun x => k1 (C0 + 33) x) "of a monoidal category: an object with a left dual: some such structure on the object exists (Mathlib `Nonempty (CategoryTheory.HasLeftDual X)`)",
  elemNoun phrase!"exponentiable object" phrase!"exponentiable objects" (fun x => k1 (C0 + 34) x) "of a monoidal category: tensoring with the object on the left has a right adjoint: some such structure on the object exists (Mathlib `Nonempty (CategoryTheory.Closed X)`)",
  elemNoun phrase!"ring object" phrase!"ring objects" (fun x => k1 (C0 + 35) x) "of a braided cartesian monoidal category: an additive commutative group object with a compatible monoid structure: some such structure on the object exists (Mathlib `Nonempty (CategoryTheory.RingObj X)`)",
  elemNoun phrase!"commutative ring object" phrase!"commutative ring objects" (fun x => k1 (C0 + 36) x) "of a braided cartesian monoidal category: a ring object with commutative multiplication: some such structure on the object exists (Mathlib `Nonempty (CategoryTheory.CommRingObj X)`)",
  elemNoun phrase!"commutative group object" phrase!"commutative group objects" (fun x => k1 (C0 + 37) x) "of a braided cartesian monoidal category: a group object with commutative multiplication: some such structure on the object exists (Mathlib `Nonempty (CategoryTheory.CommGrpObj X)`)",
  elemNoun phrase!"connecting root" phrase!"connecting roots" (fun x => k1 (C0 + 1) x) "of a quiver: a vertex with a path to every vertex (Mathlib `Quiver.RootedConnected`)"
]
-- «SegA: modifiers»
def mods : List Modifier := [
  { phrase := phrase!"jointly bounded bilinear", prenominal := true, ty := P ⟶ (Q ⟶ .par 2),
    pred := close <| lamT (P ⟶ (Q ⟶ .par 2)) (fun _ => tt) fun f => app (lift (.constAt (C0 + 435) [P, Q, .par 2])) f,
    doc := "of a map of two arguments between real normed spaces, a family of maps: as a map of the pair of its arguments it is linear in each and `‖f (x, y)‖ ≤ C ‖x‖ ‖y‖` for some `C` (Mathlib `IsBoundedBilinearMap ℝ`, over the real numbers)" },
  { phrase := phrase!"invariant under the family $v$", prenominal := false, ty := SQ,
    pred := close <| lamT (P ⟶ (Q ⟶ Q)) (fun _ => tt) fun f => lamT SQ (fun _ => tt) fun s => kk2 (C0 + 436) f s,
    doc := "of a set and a family of maps of its type to itself (a flow): every map of the family takes the set into itself (Mathlib `IsInvariant`)" },
  { phrase := phrase!"forward-invariant under the family $v$", prenominal := false, ty := SQ,
    pred := close <| lamT (P ⟶ (Q ⟶ Q)) (fun _ => tt) fun f => lamT SQ (fun _ => tt) fun s => kk2 (C0 + 437) f s,
    doc := "of a set and a family of maps of its type to itself indexed by a preordered type with zero: every map of an index `t ≥ 0` takes the set into itself (Mathlib `IsForwardInvariant`)" },
  { phrase := phrase!"spectrally real", prenominal := true, ty := P,
    pred := close <| lamT P (fun _ => tt) fun a => k1 (C0 + 439) a,
    doc := "of an element of a complex normed algebra: its complex spectrum consists of real numbers and is the real spectrum: the spectrum restricts along the real part (Mathlib `SpectrumRestricts a Complex.re`, the relation at the real numbers in the complex numbers)" },
  { phrase := phrase!"quasispectrally real", prenominal := true, ty := P,
    pred := close <| lamT P (fun _ => tt) fun a => k1 (C0 + 440) a,
    doc := "of an element of a complex normed algebra: its complex quasispectrum consists of real numbers and is the real quasispectrum (Mathlib `QuasispectrumRestricts a Complex.re`, the relation at the real numbers in the complex numbers)" },
  { phrase := phrase!"chsh-paired to $v$ against $v$ and $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun x => lamT P (fun _ => tt) fun y => lamT P (fun _ => tt) fun z => lamT P (fun _ => tt) fun a => app (app (k2 (C0 + 441) a x) y) z,
    doc := "of four elements `A₀`, `A₁`, `B₀`, `B₁` of a star monoid, said of the first: each is a self-adjoint involution and each of the first two commutes with each of the last two (Mathlib `IsCHSHTuple`)" },
  { phrase := phrase!"corner-forming beside $v$ towards $v$ and $v$ in $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun y => lamT P (fun _ => tt) fun z => lamT P (fun _ => tt) fun w => lamT RP (fun _ => tt) fun r => lamT P (fun _ => tt) fun x => app (app (app (k2 (C0 + 442) r x) y) z) w,
    doc := "of elements `x₁`, `y₁`, `x₂`, `y₂` of an additive commutative monoid and a set of pairs given as a relation, said of `x₁`: the pairs `(x₁, y₁)`, `(x₁, y₂)`, `(x₂, y₁)` are in the set and `x₁ + y₂ = x₂ + y₁` (Mathlib `IsCorner`)" },
  { phrase := phrase!"strongly regular of order $v$ of degree $v$ of overlaps $v$ and $v$", prenominal := false, ty := GR,
    pred := close <| lamT .real (fun _ => tt) fun n => lamT .real (fun _ => tt) fun d => lamT .real (fun _ => tt) fun l => lamT .real (fun _ => tt) fun m => lamT GR (fun _ => tt) fun g => app (app (app (k2 (C0 + 443) g n) d) l) m,
    doc := "of a simple graph on a finite type and natural numbers `n`, `k`, `l`, `m`: it has `n` vertices, is regular of degree `k`, two adjacent vertices have `l` common neighbours and two distinct vertices that are not adjacent have `m` (Mathlib `SimpleGraph.IsSRGWith`)" },
  { phrase := phrase!"delete-far from $v$ by $v$", prenominal := false, ty := GR,
    pred := close <| lamT (GR ⟶ .prop) (fun _ => tt) fun p => lamT .real (fun _ => tt) fun r => lamT GR (fun _ => tt) fun g => app (k2 (C0 + 445) g p) r,
    doc := "of a simple graph on a finite type, a set of graphs on it (a property of graphs) and a real number `r`: every set of edges whose deletion gives a graph of the set has at least `r` elements (Mathlib `SimpleGraph.DeleteFar`)" },
  { phrase := phrase!"scalar-regular on $v$", prenominal := false, ty := Q,
    pred := close <| lamT (SP) (fun _ => tt) fun m => lamT (Q) (fun _ => tt) fun a => app2 (lift (.constAt (C0 + 371) [Q, P])) a m,
    doc := "of an element `c` of a ring and a module over it, named as the whole set of its elements: multiplication by `c` is injective on the module (Mathlib `IsSMulRegular M c`)" },
  { phrase := phrase!"annihilating on $v$", prenominal := false, ty := Q,
    pred := close <| lamT (SP) (fun _ => tt) fun m => lamT (Q) (fun _ => tt) fun a => app2 (lift (.constAt (C0 + 372) [Q, P])) a m,
    doc := "of an element `a` of a ring and a module over it, named as the whole set of its elements: `a • x = 0` for every `x` of the module (Mathlib `Module.IsTorsionBy R M a`)" },
  { phrase := phrase!"jointly annihilating on $v$", prenominal := false, ty := SQ,
    pred := close <| lamT (SP) (fun _ => tt) fun m => lamT (SQ) (fun _ => tt) fun a => app2 (lift (.constAt (C0 + 373) [Q, P])) a m,
    doc := "of a subset `S` of a ring and a module over it, named as the whole set of its elements: `a • x = 0` for every `a` of `S` and every `x` of the module (Mathlib `Module.IsTorsionBySet R M S`)" },
  { phrase := phrase!"translation-regular on $v$", prenominal := false, ty := Q,
    pred := close <| lamT (SP) (fun _ => tt) fun m => lamT (Q) (fun _ => tt) fun a => app2 (lift (.constAt (C0 + 374) [Q, P])) a m,
    doc := "of an element `c` of an additive monoid and a set on which it acts, named as the whole set of its elements: the translation by `c` is injective (Mathlib `IsVAddRegular M c`)" },
  { phrase := phrase!"l-projecting on $v$", prenominal := false, ty := Q,
    pred := close <| lamT (SP) (fun _ => tt) fun m => lamT (Q) (fun _ => tt) fun a => app2 (lift (.constAt (C0 + 369) [Q, P])) a m,
    doc := "of an element `p` of a ring and a normed group that is a module over it, named as the whole space: `p` is idempotent and `‖x‖ = ‖p • x‖ + ‖(1 - p) • x‖` for every `x` (Mathlib `IsLprojection X p`)" },
  { phrase := phrase!"m-projecting on $v$", prenominal := false, ty := Q,
    pred := close <| lamT (SP) (fun _ => tt) fun m => lamT (Q) (fun _ => tt) fun a => app2 (lift (.constAt (C0 + 370) [Q, P])) a m,
    doc := "of an element `p` of a ring and a normed group that is a module over it, named as the whole space: `p` is idempotent and `‖x‖ = max ‖p • x‖ ‖(1 - p) • x‖` for every `x` (Mathlib `IsMprojection X p`)" },
  { phrase := phrase!"split-generating in $v$", prenominal := false, ty := cls 180 Q,
    pred := close <| lamT (SP) (fun _ => tt) fun m => lamT (cls 180 Q) (fun _ => tt) fun a => app2 (lift (.constAt (C0 + 375) [Q, P])) a m,
    doc := "of a polynomial over a field and an extension of the field, named as the whole field: the extension is a splitting field of the polynomial, which splits in it and whose roots generate it (Mathlib `Polynomial.IsSplittingField K L f`)" },
  { phrase := phrase!"localization-defining for $v$", prenominal := false, ty := Q,
    pred := close <| lamT (SP) (fun _ => tt) fun _s => lamT (Q) (fun _ => tt) fun x => app (lift (.constAt (C0 + 329) [Q, P])) x,
    doc := "of an element `x` of a commutative ring `R` and a commutative algebra `S` over `R`, named as the whole set of its elements: `S` is the localization of `R` away from `x`, at the powers of `x` (Mathlib `IsLocalization.Away x S`)" },
  { phrase := phrase!"evenly covered under $v$", prenominal := false, ty := Q,
    pred := close <| lamT (PQ) (fun _ => tt) fun f => lamT (Q) (fun _ => tt) fun x => app2 (lift (.constAt (C0 + 350) [Q, P])) f x,
    doc := "of a point of a topological space and a map from a topological space into it: the fibre over the point is discrete and the point has an open neighbourhood whose preimage is, over the neighbourhood, its product with the fibre (Mathlib `IsEvenlyCovered f x I` for the fibre `f ⁻¹ʼ {x}` as `I`; it holds for some `I` exactly when it holds for the fibre)" },
  { phrase := phrase!"homeomorphically trivial of fibre $v$", prenominal := false, ty := PQ,
    pred := close <| lamT (.par 2 ⟶ .prop) (fun _ => tt) fun _F => lamT (PQ) (fun _ => tt) fun p => app (lift (.constAt (C0 + 354) [P, Q, .par 2])) p,
    doc := "of a map `p` from a topological space `Z` to a topological space `B` and a topological space `F`, named as the whole set of its points: there is a homeomorphism of `Z` with `B × F` that takes `p` to the first projection (Mathlib `IsHomeomorphicTrivialFiberBundle F p`); read where the article reads a map from `Z` into `F`" },
  { phrase := phrase!"supported by $v$", prenominal := false, ty := P,
    pred := close <| lamT (SQ) (fun _ => tt) fun s => lamT (P) (fun _ => tt) fun x => app2 (lift (.constAt (C0 + 305) [P, Q, .par 2])) s x,
    doc := "of a point `b` of a set acted on by a group `G` and a subset `s` of another set acted on by `G`: every element of `G` that fixes each point of `s` fixes `b` (Mathlib `MulAction.Supports`); read where the article reads a map from the set of `b` into the set of `s`" },
  { phrase := phrase!"supported by $v$", prenominal := false, ty := P,
    pred := close <| lamT (SP) (fun _ => tt) fun s => lamT (P) (fun _ => tt) fun x => app2 (lift (.constAt (C0 + 305) [P, P, Q])) s x,
    doc := "of a point `b` and a subset `s` of a set acted on by a group `G`: every element of `G` that fixes each point of `s` fixes `b` (Mathlib `MulAction.Supports`, of one set)" },
  { phrase := phrase!"additively supported by $v$", prenominal := false, ty := P,
    pred := close <| lamT (SQ) (fun _ => tt) fun s => lamT (P) (fun _ => tt) fun x => app2 (lift (.constAt (C0 + 306) [P, Q, .par 2])) s x,
    doc := "of a point `b` of a set acted on by an additive monoid `G` and a subset `s` of another set acted on by `G`: every element of `G` that fixes each point of `s` fixes `b` (Mathlib `AddAction.Supports`); read where the article reads a map from the set of `b` into the set of `s`" },
  { phrase := phrase!"additively supported by $v$", prenominal := false, ty := P,
    pred := close <| lamT (SP) (fun _ => tt) fun s => lamT (P) (fun _ => tt) fun x => app2 (lift (.constAt (C0 + 306) [P, P, Q])) s x,
    doc := "of a point `b` and a subset `s` of a set acted on by an additive monoid `G`: every element of `G` that fixes each point of `s` fixes `b` (Mathlib `AddAction.Supports`, of one set)" },
  { phrase := phrase!"fibrating $v$ over $v$", prenominal := false, ty := PQ,
    pred := close <| lamT (RP) (fun _ => tt) fun r => lamT (Q ⟶ Q ⟶ .prop) (fun _ => tt) fun s => lamT (PQ) (fun _ => tt) fun f => app (app2 (lift (.constAt (C0 + 315) [P, Q])) r s) f,
    doc := "of a map between two sets with a relation each: whenever `b` is related to `f a` in the second, `b` is the image of some `a′` related to `a` in the first (Mathlib `Relation.Fibration`)" },
  { phrase := phrase!"multiplicatively indecomposable for $v$ on $v$", prenominal := false, ty := P,
    pred := close <| lamT (PQ) (fun _ => tt) fun v => lamT (SP) (fun _ => tt) fun s => lamT (P) (fun _ => tt) fun i => app (kk2 (C0 + 256) v s) i,
    doc := "of an index, a family of elements of a monoid and a set of indices: the index is in the set, and its member is the product of two members at indices of the set only where one of the two is `1` (Mathlib `IsMulIndecomposable`)" },
  { phrase := phrase!"additively indecomposable for $v$ on $v$", prenominal := false, ty := P,
    pred := close <| lamT (PQ) (fun _ => tt) fun v => lamT (SP) (fun _ => tt) fun s => lamT (P) (fun _ => tt) fun i => app (kk2 (C0 + 257) v s) i,
    doc := "of an index, a family of elements of an additive monoid and a set of indices: the index is in the set, and its member is the sum of two members at indices of the set only where one of the two is `0` (Mathlib `IsAddIndecomposable`)" },
  { phrase := phrase!"trivially vanishing against $v$", prenominal := false, ty := P ⟶ .par 2,
    pred := close <| lamT (PQ) (fun _ => tt) fun x => lamT (P ⟶ .par 2) (fun _ => tt) fun f => app2 (lift (.constAt (C0 + 261) [P, .par 2, Q])) f x,
    doc := "of a finite family of scalars `f` of a commutative ring and a family `x` of elements of a module with the same indices: there are finitely many `y_j` and scalars `a_ij` with `x_i = Σ_j a_ij y_j` and `Σ_i f_i a_ij = 0`, so that `Σ_i f_i x_i = 0` for a trivial reason (Mathlib `Module.IsTrivialRelation`)" },
  { phrase := phrase!"many-one reducible to $v$", prenominal := false, ty := SP,
    pred := close <| lamT (SQ) (fun _ => tt) fun q => lamT (SP) (fun _ => tt) fun p => kk2 (C0 + 409) p q,
    doc := "of a subset `A` of a primcodable set and a subset `B` of another: a computable map `f` has `x ∈ A ↔ f x ∈ B` (Mathlib `ManyOneReducible`); read where the article reads a map between the two sets" },
  { phrase := phrase!"many-one reducible to $v$", prenominal := false, ty := SP,
    pred := close <| lamT (SP) (fun _ => tt) fun q => lamT (SP) (fun _ => tt) fun p => app2 (lift (.constAt (C0 + 409) [P, P])) p q,
    doc := "of two subsets `A`, `B` of a primcodable set: a computable map `f` has `x ∈ A ↔ f x ∈ B` (Mathlib `ManyOneReducible`)" },
  { phrase := phrase!"many-one equivalent to $v$", prenominal := false, ty := SP,
    pred := close <| lamT (SQ) (fun _ => tt) fun q => lamT (SP) (fun _ => tt) fun p => kk2 (C0 + 410) p q,
    doc := "of a subset `A` of a primcodable set and a subset `B` of another: each is many-one reducible to the other (Mathlib `ManyOneEquiv`); read where the article reads a map between the two sets" },
  { phrase := phrase!"many-one equivalent to $v$", prenominal := false, ty := SP,
    pred := close <| lamT (SP) (fun _ => tt) fun q => lamT (SP) (fun _ => tt) fun p => app2 (lift (.constAt (C0 + 410) [P, P])) p q,
    doc := "of two subsets `A`, `B` of a primcodable set: each is many-one reducible to the other (Mathlib `ManyOneEquiv`)" },
  { phrase := phrase!"one-one reducible to $v$", prenominal := false, ty := SP,
    pred := close <| lamT (SQ) (fun _ => tt) fun q => lamT (SP) (fun _ => tt) fun p => kk2 (C0 + 411) p q,
    doc := "of a subset `A` of a primcodable set and a subset `B` of another: an injective computable map `f` has `x ∈ A ↔ f x ∈ B` (Mathlib `OneOneReducible`); read where the article reads a map between the two sets" },
  { phrase := phrase!"one-one reducible to $v$", prenominal := false, ty := SP,
    pred := close <| lamT (SP) (fun _ => tt) fun q => lamT (SP) (fun _ => tt) fun p => app2 (lift (.constAt (C0 + 411) [P, P])) p q,
    doc := "of two subsets `A`, `B` of a primcodable set: an injective computable map `f` has `x ∈ A ↔ f x ∈ B` (Mathlib `OneOneReducible`)" },
  { phrase := phrase!"one-one equivalent to $v$", prenominal := false, ty := SP,
    pred := close <| lamT (SQ) (fun _ => tt) fun q => lamT (SP) (fun _ => tt) fun p => kk2 (C0 + 412) p q,
    doc := "of a subset `A` of a primcodable set and a subset `B` of another: each is one-one reducible to the other (Mathlib `OneOneEquiv`); read where the article reads a map between the two sets" },
  { phrase := phrase!"one-one equivalent to $v$", prenominal := false, ty := SP,
    pred := close <| lamT (SP) (fun _ => tt) fun q => lamT (SP) (fun _ => tt) fun p => app2 (lift (.constAt (C0 + 412) [P, P])) p q,
    doc := "of two subsets `A`, `B` of a primcodable set: each is one-one reducible to the other (Mathlib `OneOneEquiv`)" },
  { phrase := phrase!"sl2-primitive of weight $v$ for $v$ with $v$ and $v$", prenominal := false, ty := P,
    pred := close <| lamT (.par 2) (fun _ => tt) fun w => lamT Q (fun _ => tt) fun h => lamT Q (fun _ => tt) fun e => lamT Q (fun _ => tt) fun f => lamT P (fun _ => tt) fun m => app (app (app (app (app (lift (.constAt (C0 + 427) [P, Q, .par 2])) h) e) f) m) w,
    doc := "`sl2-primitive`, of an element `m` of a module over a commutative ring `R` that is a Lie ring module over a Lie ring `L`, a scalar `μ` and three elements `h`, `e`, `f` of `L`: `h`, `e`, `f` are an sl2-triple, `m` is not `0`, `⁅h, m⁆ = μ • m` and `⁅e, m⁆ = 0` (Mathlib `IsSl2Triple.HasPrimitiveVectorWith t m μ`, with the triple `t : IsSl2Triple h e f` as part of the statement)" },
  { phrase := phrase!"negation-total as an additive submonoid", prenominal := false, ty := SP,
    pred := close <| lamT SP (fun _ => tt) (k1 (C0 + 377)),
    doc := "of a subset of a group: an additive submonoid that contains `a` or `-a` for every `a` (Mathlib `HasMemOrNegMem`, of the `AddSubmonoid` with these elements; Mathlib has it for any type of subobjects)" },
  { phrase := phrase!"inversion-total as a submonoid", prenominal := false, ty := SP,
    pred := close <| lamT SP (fun _ => tt) (k1 (C0 + 378)),
    doc := "of a subset of a group: a submonoid that contains `a` or `a⁻¹` for every `a` (Mathlib `HasMemOrInvMem`, of the `Submonoid` with these elements; Mathlib has it for any type of subobjects)" },
  { phrase := phrase!"unit-reflecting", prenominal := true, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) (kk1 (C0 + 379)),
    doc := "of a map between monoids: a homomorphism of monoids for which `a` is a unit whenever `f a` is; of rings, a local homomorphism (Mathlib `IsLocalHom`, of the `MonoidHom` with these values)" },
  { phrase := phrase!"cauchy-complete", prenominal := true, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) (kk1 (C0 + 380)),
    doc := "of a map from a ring to an ordered field: an absolute value for which every Cauchy sequence of the ring has a limit (Mathlib `CauSeq.IsComplete`)" },
  { phrase := phrase!"of unique differentiability", prenominal := false, ty := SP,
    pred := close <| lamT SP (fun _ => tt) (kk1 (C0 + 386)),
    doc := "of a subset of a normed space over a nontrivially normed field: at each of its points the tangent cone spans a dense subspace, so that a derivative within the set is unique (Mathlib `UniqueDiffOn 𝕜 s`)" },
  { phrase := phrase!"of unique differentiability at $v$", prenominal := false, ty := SP,
    pred := close <| lamT P (fun _ => tt) fun x => lamT SP (fun _ => tt) fun s => kk2 (C0 + 387) s x,
    doc := "of a subset of a normed space over a nontrivially normed field and a point: the point is in the closure of the set and the tangent cone of the set at the point spans a dense subspace (Mathlib `UniqueDiffWithinAt 𝕜 s x`)" },
  { phrase := phrase!"flowing along $v$", prenominal := false, ty := SEQ,
    pred := close <| lamT (P ⟶ P) (fun _ => tt) fun v => lamT SEQ (fun _ => tt) fun g => k2 (C0 + 389) g v,
    doc := "of a curve `γ : ℝ → E` in a real normed space and a vector field `v : E → E`: an integral curve, `γ` has the derivative `v (γ t)` at every `t` (Mathlib `IsIntegralCurve γ v`, for a vector field that does not depend on time)" },
  { phrase := phrase!"flowing along $v$ on $v$", prenominal := false, ty := SEQ,
    pred := close <| lamT (P ⟶ P) (fun _ => tt) fun v => lamT (.real ⟶ .prop) (fun _ => tt) fun s => lamT SEQ (fun _ => tt) fun g => app (k2 (C0 + 390) g v) s,
    doc := "of a curve, a vector field and a set of real numbers: the curve has the derivative `v (γ t)` within the set at every `t` of the set (Mathlib `IsIntegralCurveOn γ v s`, for a vector field that does not depend on time)" },
  { phrase := phrase!"flowing along $v$ near $v$", prenominal := false, ty := SEQ,
    pred := close <| lamT (P ⟶ P) (fun _ => tt) fun v => lamT .real (fun _ => tt) fun t => lamT SEQ (fun _ => tt) fun g => app (k2 (C0 + 391) g v) t,
    doc := "of a curve, a vector field and a real number: the curve is an integral curve of the field on a neighbourhood of the number (Mathlib `IsIntegralCurveAt γ v t`, for a vector field that does not depend on time)" },
  { phrase := phrase!"uniformly convex on $v$ with modulus function $v$", prenominal := false, ty := P ⟶ .real,
    pred := close <| lamT SP (fun _ => tt) fun a => lamT (.real ⟶ .real) (fun _ => tt) fun m => lamT (P ⟶ .real) (fun _ => tt) fun f => app (k2 (C0 + 393) f a) m,
    doc := "of a real function on a real normed space, a convex subset and a function `φ` of real numbers: on the subset, `f (a x + b y) ≤ a f x + b f y - a b φ ‖x - y‖` for weights `a + b = 1` (Mathlib `UniformConvexOn s φ f`)" },
  { phrase := phrase!"uniformly concave on $v$ with modulus function $v$", prenominal := false, ty := P ⟶ .real,
    pred := close <| lamT SP (fun _ => tt) fun a => lamT (.real ⟶ .real) (fun _ => tt) fun m => lamT (P ⟶ .real) (fun _ => tt) fun f => app (k2 (C0 + 394) f a) m,
    doc := "of a real function on a real normed space, a convex subset and a function `φ` of real numbers: on the subset, `a f x + b f y + a b φ ‖x - y‖ ≤ f (a x + b y)` for weights `a + b = 1` (Mathlib `UniformConcaveOn s φ f`)" },
  { phrase := phrase!"additively $v$-approximate", prenominal := true, ty := SP,
    pred := close <| lamT .real (fun _ => tt) fun c => lamT SP (fun _ => tt) fun a => k2 (C0 + 395) c a,
    doc := "of a subset of an additive group: a `K`-approximate additive subgroup, which has `0`, is symmetric and whose sumset with itself is covered by `K` translates of it (Mathlib `IsApproximateAddSubgroup K A`)" },
  { phrase := phrase!"additively freiman of order $v$ on $v$ into $v$", prenominal := false, ty := PQ,
    pred := close <| lamT .real (fun _ => tt) fun n => lamT SP (fun _ => tt) fun a => lamT SQ (fun _ => tt) fun b => lamT PQ (fun _ => tt) fun f => app (app (kk2 (C0 + 398) f n) a) b,
    doc := "of a map between commutative monoids, a natural number `n` and subsets of the two: it maps the first set into the second and preserves the sums of `n` elements of the first: an additive Freiman homomorphism of order `n` (Mathlib `IsAddFreimanHom n A B f`)" },
  { phrase := phrase!"additively freiman-bijective of order $v$ on $v$ onto $v$", prenominal := false, ty := PQ,
    pred := close <| lamT .real (fun _ => tt) fun n => lamT SP (fun _ => tt) fun a => lamT SQ (fun _ => tt) fun b => lamT PQ (fun _ => tt) fun f => app (app (kk2 (C0 + 399) f n) a) b,
    doc := "of a map between commutative monoids, a natural number `n` and subsets of the two: it maps the first set bijectively onto the second, and sums of `n` elements of the first are equal exactly where the sums of their images are: an additive Freiman isomorphism of order `n` (Mathlib `IsAddFreimanIso n A B f`)" },
  { phrase := phrase!"freiman of order $v$ on $v$ into $v$", prenominal := false, ty := PQ,
    pred := close <| lamT .real (fun _ => tt) fun n => lamT SP (fun _ => tt) fun a => lamT SQ (fun _ => tt) fun b => lamT PQ (fun _ => tt) fun f => app (app (kk2 (C0 + 400) f n) a) b,
    doc := "of a map between commutative monoids, a natural number `n` and subsets of the two: it maps the first set into the second and preserves the products of `n` elements of the first: a Freiman homomorphism of order `n` (Mathlib `IsMulFreimanHom n A B f`)" },
  { phrase := phrase!"freiman-bijective of order $v$ on $v$ onto $v$", prenominal := false, ty := PQ,
    pred := close <| lamT .real (fun _ => tt) fun n => lamT SP (fun _ => tt) fun a => lamT SQ (fun _ => tt) fun b => lamT PQ (fun _ => tt) fun f => app (app (kk2 (C0 + 401) f n) a) b,
    doc := "of a map between commutative monoids, a natural number `n` and subsets of the two: it maps the first set bijectively onto the second, and products of `n` elements of the first are equal exactly where the products of their images are: a Freiman isomorphism of order `n` (Mathlib `IsMulFreimanIso n A B f`)" },
  { phrase := phrase!"base-exchanging", prenominal := true, ty := (SP ⟶ .prop),
    pred := close <| lamT (SP ⟶ .prop) (fun _ => tt) (k1 (C0 + 402)),
    doc := "of a set of subsets: for two of them `B`, `B'` and an element `e` of `B` not in `B'`, some `f` of `B'` not in `B` makes `B` without `e` and with `f` one of them: the exchange property of the bases of a matroid (Mathlib `Matroid.ExchangeProperty`)" },
  { phrase := phrase!"maximally extendable within $v$", prenominal := false, ty := (SP ⟶ .prop),
    pred := close <| lamT SP (fun _ => tt) fun x => lamT (SP ⟶ .prop) (fun _ => tt) fun c => k2 (C0 + 403) c x,
    doc := "of a set of subsets and a subset `X`: every one of them that lies in `X` lies in one that is maximal among those in `X` (Mathlib `Matroid.ExistsMaximalSubsetProperty P X`)" },
  { phrase := phrase!"uniform of size $v$", prenominal := false, ty := (SP ⟶ .prop),
    pred := close <| lamT .real (fun _ => tt) fun n => lamT (SP ⟶ .prop) (fun _ => tt) fun c => k2 (C0 + 404) c n,
    doc := "of a set of subsets and a natural number `n`: every one of them is finite with `n` elements (Mathlib `Set.Sized n`, of the finite sets)" },
  { phrase := phrase!"size-intersecting along $v$", prenominal := false, ty := (SP ⟶ .prop),
    pred := close <| lamT (.real ⟶ .prop) (fun _ => tt) fun l => lamT (SP ⟶ .prop) (fun _ => tt) fun c => k2 (C0 + 405) c l,
    doc := "of a set of finite subsets and a set `L` of natural numbers: the number of common elements of two different ones of them is in `L`: an `L`-intersecting family (Mathlib `Set.IsIntersectingOf L`, of the finite sets)" },
  { phrase := phrase!"recursively enumerable", prenominal := true, ty := SP,
    pred := close <| lamT SP (fun _ => tt) (k1 (C0 + 413)),
    doc := "of a subset of a primcodable set: the domain of a partial recursive function (Mathlib `REPred`)" },
  { phrase := phrase!"primitive recursively bounded", prenominal := true, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) (kk1 (C0 + 414)),
    doc := "of a map between primcodable sets: the code of its value is at most a primitive recursive function of the code of the argument (Mathlib `Primrec.PrimrecBounded`)" },
  { phrase := phrase!"fixed-point-free", prenominal := true, ty := (P ⟶ P),
    pred := close <| lamT (P ⟶ P) (fun _ => tt) fun x1 => k1 (C0 + 303) x1,
    doc := "of a map of a set with a `1` to itself, meant for an endomorphism of a group: `1` is its only fixed point (Mathlib `MonoidHom.FixedPointFree`)" },
  { phrase := phrase!"parabolic", prenominal := true, ty := MAT,
    pred := close <| lamT MAT (fun _ => tt) fun x1 => app ((lift (.constAt (C0 + 309) [P, Q]))) x1,
    doc := "of a square matrix indexed by a set of two elements, a `2 × 2` matrix: not a multiple of the identity, with discriminant `tr(A)^2 - 4 det(A) = 0` (Mathlib `Matrix.IsParabolic`, of the matrix indexed by `Fin 2`; no matrix of another size is parabolic)" },
  { phrase := phrase!"elliptic", prenominal := true, ty := MAT,
    pred := close <| lamT MAT (fun _ => tt) fun x1 => app ((lift (.constAt (C0 + 310) [P, Q]))) x1,
    doc := "of a square matrix indexed by a set of two elements, a `2 × 2` matrix: with negative discriminant `tr(A)^2 - 4 det(A)` (Mathlib `Matrix.IsElliptic`, of the matrix indexed by `Fin 2`; no matrix of another size is elliptic)" },
  { phrase := phrase!"hyperbolic", prenominal := true, ty := MAT,
    pred := close <| lamT MAT (fun _ => tt) fun x1 => app ((lift (.constAt (C0 + 311) [P, Q]))) x1,
    doc := "of a square matrix indexed by a set of two elements, a `2 × 2` matrix: with positive discriminant `tr(A)^2 - 4 det(A)` (Mathlib `Matrix.IsHyperbolic`, of the matrix indexed by `Fin 2`; no matrix of another size is hyperbolic)" },
  { phrase := phrase!"semiconjugating the operation $v$ to the operation $v$", prenominal := false, ty := PQ,
    pred := close <| lamT (P ⟶ P ⟶ P) (fun _ => tt) fun x1 => lamT (Q ⟶ Q ⟶ Q) (fun _ => tt) fun x2 => lamT PQ (fun _ => tt) fun x3 => app (app (app ((lift (.constAt (C0 + 314) [P, Q]))) x3) x1) x2,
    doc := "of a map between two sets with a binary operation each: `f (x ⋆ y) = f x ⋄ f y` (Mathlib `Function.Semiconj₂`)" },
  { phrase := phrase!"saddle-pointed at $v$ against $v$ over $v$ against $v$", prenominal := false, ty := (P ⟶ (Q ⟶ .par 2)),
    pred := close <| lamT P (fun _ => tt) fun x1 => lamT Q (fun _ => tt) fun x2 => lamT SP (fun _ => tt) fun x3 => lamT SQ (fun _ => tt) fun x4 => lamT (P ⟶ (Q ⟶ .par 2)) (fun _ => tt) fun x5 => app (app (app (app (app ((lift (.constAt (C0 + 317) [P, Q, .par 2]))) x5) x3) x4) x1) x2,
    doc := "of a map of two arguments into a preordered set (a family of maps), a point `a` and a point `b`, a set `X` of first and a set `Y` of second arguments: `f a y ≤ f x b` for all `x` in `X` and `y` in `Y` (Mathlib `IsSaddlePointOn X Y f a b`)" },
  { phrase := phrase!"separably contracting $v$ for exponent $v$", prenominal := false, ty := POL,
    pred := close <| lamT POL (fun _ => tt) fun x1 => lamT .real (fun _ => tt) fun x2 => lamT POL (fun _ => tt) fun x3 => app (k2 (C0 + 333) x1 x2) x3,
    doc := "of a polynomial `g` over a commutative ring, a polynomial `f` and a natural number `q`: `g` is separable and `f = g(X^{q^m})` for some `m` (Mathlib `Polynomial.IsSeparableContraction q f g`)" },
  { phrase := phrase!"cellular relative to $v$", prenominal := false, ty := SP,
    pred := close <| lamT SP (fun _ => tt) fun x1 => lamT SP (fun _ => tt) fun x2 => k2 (C0 + 343) x2 x1,
    doc := "of a subset of a topological space and a subset: a CW complex relative to the subset: it is obtained from the subset by attaching cells; some such structure exists (Mathlib `Nonempty (Topology.RelCWComplex C D)`)" },
  { phrase := phrase!"finitely cellular relative to $v$", prenominal := false, ty := SP,
    pred := close <| lamT SP (fun _ => tt) fun x1 => lamT SP (fun _ => tt) fun x2 => k2 (C0 + 344) x2 x1,
    doc := "of a subset of a topological space and a subset: a CW complex relative to the subset with finitely many cells, for some such structure (Mathlib `Topology.RelCWComplex.Finite`)" },
  { phrase := phrase!"cellular of finite type relative to $v$", prenominal := false, ty := SP,
    pred := close <| lamT SP (fun _ => tt) fun x1 => lamT SP (fun _ => tt) fun x2 => k2 (C0 + 345) x2 x1,
    doc := "of a subset of a topological space and a subset: a CW complex relative to the subset with finitely many cells in each dimension, for some such structure (Mathlib `Topology.RelCWComplex.FiniteType`)" },
  { phrase := phrase!"cellular of finite dimension relative to $v$", prenominal := false, ty := SP,
    pred := close <| lamT SP (fun _ => tt) fun x1 => lamT SP (fun _ => tt) fun x2 => k2 (C0 + 346) x2 x1,
    doc := "of a subset of a topological space and a subset: a CW complex relative to the subset with cells of bounded dimension, for some such structure (Mathlib `Topology.RelCWComplex.FiniteDimensional`)" },
  { phrase := phrase!"evenly covering over $v$", prenominal := false, ty := PQ,
    pred := close <| lamT SQ (fun _ => tt) fun x1 => lamT PQ (fun _ => tt) fun x2 => kk2 (C0 + 348) x2 x1,
    doc := "of a map between topological spaces and a subset of the target: every point of the subset has a neighbourhood whose preimage is a product of the neighbourhood with the fibre, a discrete space (Mathlib `IsCoveringMapOn`)" },
  { phrase := phrase!"locally homeomorphic on $v$", prenominal := false, ty := PQ,
    pred := close <| lamT SP (fun _ => tt) fun x1 => lamT PQ (fun _ => tt) fun x2 => kk2 (C0 + 349) x2 x1,
    doc := "of a map between topological spaces and a subset of the domain: every point of the subset has an open neighbourhood on which the map is a homeomorphism onto an open set (Mathlib `IsLocalHomeomorphOn`)" },
  { phrase := phrase!"quotient-covering", prenominal := true, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun x1 => app ((lift (.constAt (C0 + 351) [P, Q, .par 2]))) x1,
    doc := "of a map from a topological space on which a group acts to a topological space: a quotient map whose fibres are the orbits, the action continuous in the point, and every point has a neighbourhood that only the neutral element translates to a set meeting it (Mathlib `IsQuotientCoveringMap f G`)" },
  { phrase := phrase!"additively quotient-covering", prenominal := true, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun x1 => app ((lift (.constAt (C0 + 352) [P, Q, .par 2]))) x1,
    doc := "of a map from a topological space on which a group acts to a topological space: a quotient map whose fibres are the orbits, the action continuous in the point, and every point has a neighbourhood that only the neutral element translates to a set meeting it (Mathlib `IsAddQuotientCoveringMap f G`)" },
  { phrase := phrase!"lie-regular", prenominal := true, ty := P,
    pred := close <| lamT P (fun _ => tt) fun x1 => kk1 (C0 + 361) x1,
    doc := "`Lie-regular`, of an element `x` of a Lie algebra that is finite and free as a module over its scalars: the coefficient of index the rank of the characteristic polynomial of `ad x` is not `0` (Mathlib `LieAlgebra.IsRegular R x`)" },
  { phrase := phrase!"visible from $v$ through $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun x1 => lamT SP (fun _ => tt) fun x2 => lamT P (fun _ => tt) fun x3 => app (k2 (C0 + 363) x2 x1) x3,
    doc := "of two points of a real normed space and a subset: no point of the subset lies strictly between them (Mathlib `IsVisible ℝ s x y`; Mathlib has it for an affine space over an ordered field, three types: here the space is a real normed space as an affine space over itself)" },
  { phrase := phrase!"uniformly summable", prenominal := true, ty := P ⟶ (Q ⟶ .par 2),
    pred := close <| lamT (P ⟶ (Q ⟶ .par 2)) (fun _ => tt) fun x0 => app (lift (.constAt (C0 + 248) [P, Q, .par 2])) x0,
    doc := "of a family of maps into an additive commutative monoid with a uniform structure: the finite partial sums converge uniformly to some map (Mathlib `SummableUniformly`)" },
  { phrase := phrase!"locally uniformly summable", prenominal := true, ty := P ⟶ (Q ⟶ .par 2),
    pred := close <| lamT (P ⟶ (Q ⟶ .par 2)) (fun _ => tt) fun x0 => app (lift (.constAt (C0 + 249) [P, Q, .par 2])) x0,
    doc := "of a family of maps from a topological space into an additive commutative monoid with a uniform structure: the finite partial sums converge locally uniformly to some map (Mathlib `SummableLocallyUniformly`)" },
  { phrase := phrase!"uniformly multipliable", prenominal := true, ty := P ⟶ (Q ⟶ .par 2),
    pred := close <| lamT (P ⟶ (Q ⟶ .par 2)) (fun _ => tt) fun x0 => app (lift (.constAt (C0 + 250) [P, Q, .par 2])) x0,
    doc := "of a family of maps into a commutative monoid with a uniform structure (read where it is a commutative ring): the finite partial products converge uniformly to some map (Mathlib `MultipliableUniformly`)" },
  { phrase := phrase!"locally uniformly multipliable", prenominal := true, ty := P ⟶ (Q ⟶ .par 2),
    pred := close <| lamT (P ⟶ (Q ⟶ .par 2)) (fun _ => tt) fun x0 => app (lift (.constAt (C0 + 251) [P, Q, .par 2])) x0,
    doc := "of a family of maps from a topological space into a commutative monoid with a uniform structure (read where it is a commutative ring): the finite partial products converge locally uniformly to some map (Mathlib `MultipliableLocallyUniformly`)" },
  { phrase := phrase!"finitely compact-open covering $v$", prenominal := false, ty := P ⟶ (Q ⟶ .par 2),
    pred := close <| lamT (.par 2 ⟶ .prop) (fun _ => tt) fun x0 => lamT (P ⟶ (Q ⟶ .par 2)) (fun _ => tt) fun x1 => app2 (lift (.constAt (C0 + 252) [P, Q, .par 2])) x1 x0,
    doc := "of a family of maps from a topological space into a set and a subset of the target: the subset is a finite union of images of compact open sets under members of the family (Mathlib `IsCompactOpenCovered`, for a family of maps from one space)" },
  { phrase := phrase!"series-evaluable", prenominal := true, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun x0 => kk1 (C0 + 254) x0,
    doc := "of a family of elements of a commutative ring with a topology: every member is topologically nilpotent and the family tends to `0` along the cofinite filter, so that power series in these variables can be evaluated at it (Mathlib `MvPowerSeries.HasEval`)" },
  { phrase := phrase!"weight-torsion-free", prenominal := true, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun x0 => kk1 (C0 + 255) x0,
    doc := "of a family of elements of an additive commutative monoid, the weights of variables: `n • w_i = 0` for a natural number `n` only where `n = 0` (Mathlib `MvPolynomial.NonTorsionWeight`)" },
  { phrase := phrase!"inextensibly linearly independent", prenominal := true, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun x0 => app (lift (.constAt (C0 + 258) [P, Q, .par 2])) x0,
    doc := "of a family of vectors of a module over a ring: linearly independent, and every linearly independent family of which it is a subfamily has the same members (Mathlib `LinearIndependent.Maximal`, of a family that is linearly independent)" },
  { phrase := phrase!"lexicographically below $v$", prenominal := false, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun x0 => lamT PQ (fun _ => tt) fun x1 => kk2 (C0 + 262) x1 x0,
    doc := "of two maps from a type with `<` into a type with `<`: at some index the first is less and at all smaller indices the two agree (Mathlib `Pi.Lex (· < ·) (· < ·)`, for maps into one type)" },
  { phrase := phrase!"in the configuration cylinder of $v$ over $v$", prenominal := false, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun x0 => lamT SP (fun _ => tt) fun x1 => lamT PQ (fun _ => tt) fun x2 => app (kk2 (C0 + 267) x0 x1) x2,
    doc := "of a map, a map `x` and a finite set of arguments: it agrees with `x` on the set (Mathlib `y ∈ SymbolicDynamics.FullShift.cylinder U x`, for the finite set of the elements of the subset, which is empty where the subset is infinite)" },
  { phrase := phrase!"internally direct", prenominal := true, ty := P ⟶ SQ,
    pred := close <| lamT (P ⟶ SQ) (fun _ => tt) fun x0 => kk1 (C0 + 268) x0,
    doc := "of a family of additive submonoids of an additive commutative monoid: the map from their direct sum to the monoid is bijective, every element is uniquely a finite sum of elements of the members (Mathlib `DirectSum.IsInternal`, of the additive submonoids with these elements)" },
  { phrase := phrase!"homogeneously splitting $v$", prenominal := false, ty := P ⟶ SQ,
    pred := close <| lamT SQ (fun _ => tt) fun x0 => lamT (P ⟶ SQ) (fun _ => tt) fun x1 => kk2 (C0 + 269) x1 x0,
    doc := "of a family of additive submonoids of an additive commutative monoid and an additive submonoid: the family decomposes the monoid, and every homogeneous component of an element of the submonoid is in the submonoid (Mathlib `DirectSum.SetLike.IsHomogeneous`, of the additive submonoids with these elements and some decomposition)" },
  { phrase := phrase!"basis-forming on $v$", prenominal := false, ty := P ⟶ SQ,
    pred := close <| lamT SP (fun _ => tt) fun x0 => lamT (P ⟶ SQ) (fun _ => tt) fun x1 => kk2 (C0 + 272) x1 x0,
    doc := "of a family of subsets and a set of indices: the set of indices is not empty, and the intersection of two members at indices of the set contains a member at an index of the set (Mathlib `Filter.IsBasis`, with the set of indices as the predicate)" },
  { phrase := phrase!"countably basis-forming on $v$", prenominal := false, ty := P ⟶ SQ,
    pred := close <| lamT SP (fun _ => tt) fun x0 => lamT (P ⟶ SQ) (fun _ => tt) fun x1 => kk2 (C0 + 273) x1 x0,
    doc := "of a family of subsets and a set of indices: a basis of a filter on the set of indices, which is countable (Mathlib `Filter.IsCountableBasis`, with the set of indices as the predicate)" },
  { phrase := phrase!"antitonely basis-forming", prenominal := true, ty := P ⟶ SQ,
    pred := close <| lamT (P ⟶ SQ) (fun _ => tt) fun x0 => kk1 (C0 + 274) x0,
    doc := "of a family of subsets indexed by a preordered set: a basis of a filter (on all indices) that is decreasing (Mathlib `Filter.IsAntitoneBasis`)" },
  { phrase := phrase!"filtration-forming over $v$", prenominal := false, ty := P ⟶ SQ,
    pred := close <| lamT (P ⟶ SQ) (fun _ => tt) fun x0 => lamT (P ⟶ SQ) (fun _ => tt) fun x1 => kk2 (C0 + 275) x1 x0,
    doc := "of two families of subsets indexed by a preordered set: the first is increasing, and the member of the second at `j` is the least set that contains the members of the first at all `i < j` (Mathlib `IsFiltration F F_lt`, for subsets)" },
  { phrase := phrase!"ring-filtration-forming over $v$", prenominal := false, ty := P ⟶ SQ,
    pred := close <| lamT (P ⟶ SQ) (fun _ => tt) fun x0 => lamT (P ⟶ SQ) (fun _ => tt) fun x1 => kk2 (C0 + 276) x1 x0,
    doc := "of two families of additive submonoids of a ring indexed by a partially ordered additive monoid: a filtration with `1` in the member at `0` and the product of elements of the members at `i` and `j` in the member at `i + j` (Mathlib `IsRingFiltration F F_lt`, of the additive submonoids with these elements)" },
  { phrase := phrase!"lower-section-open", prenominal := true, ty := P ⟶ SQ,
    pred := close <| lamT (P ⟶ SQ) (fun _ => tt) fun x0 => kk1 (C0 + 277) x0,
    doc := "of a set-valued map on a topological space (a relation from it): for every `y` the set of the `x` whose value contains `y` is open (Mathlib `HasOpenLowerSections`)" },
  { phrase := phrase!"lower-section-open on $v$", prenominal := false, ty := P ⟶ SQ,
    pred := close <| lamT SP (fun _ => tt) fun x0 => lamT (P ⟶ SQ) (fun _ => tt) fun x1 => kk2 (C0 + 278) x1 x0,
    doc := "of a set-valued map on a topological space (a relation from it) and a subset: its lower sections are open relative to the subset (Mathlib `HasOpenLowerSectionsOn`)" },
  { phrase := phrase!"cograph-open", prenominal := true, ty := P ⟶ SQ,
    pred := close <| lamT (P ⟶ SQ) (fun _ => tt) fun x0 => kk1 (C0 + 279) x0,
    doc := "of a set-valued map between topological spaces (a relation): the set of the pairs `(x, y)` with `y` not in the value at `x` is open in the product (Mathlib `HasOpenCGraph`)" },
  { phrase := phrase!"in the sequence cylinder of $v$ of length $v$", prenominal := false, ty := (.real ⟶ P),
    pred := close <| lamT (.real ⟶ P) (fun _ => tt) fun x0 => lamT .real (fun _ => tt) fun x1 => lamT (.real ⟶ P) (fun _ => tt) fun x2 => app (k2 (C0 + 284) x0 x1) x2,
    doc := "of a sequence in a type, a sequence `x` and a natural number `n`: its terms at `0, …, n - 1` are those of `x` (Mathlib `y ∈ PiNat.cylinder x n`, for sequences in one type)" },
  { phrase := phrase!"net-elliptic along the integers", prenominal := false, ty := (.real ⟶ P),
    pred := close <| lamT (.real ⟶ P) (fun _ => tt) fun x0 => k1 (C0 + 286) x0,
    doc := "of a sequence in a commutative ring indexed by the integers: it satisfies the elliptic net relation `W(p+q+s) W(p-q) W(r+s) W(r) - … = 0` for all integers `p`, `q`, `r`, `s` (Mathlib `IsEllipticNet`, of the values at the integers)" },
  { phrase := phrase!"unit-speed on $v$", prenominal := false, ty := (.real ⟶ P),
    pred := close <| lamT (.real ⟶ .prop) (fun _ => tt) fun x0 => lamT (.real ⟶ P) (fun _ => tt) fun x1 => k2 (C0 + 287) x1 x0,
    doc := "of a map from the real numbers into an extended pseudometric space and a set of real numbers: its variation between two points `x ≤ y` of the set is `y - x` (Mathlib `HasUnitSpeedOn`)" },
  { phrase := phrase!"additively block-partitioning", prenominal := false, ty := (SP ⟶ .prop),
    pred := close <| lamT (SP ⟶ .prop) (fun _ => tt) fun x0 => kk1 (C0 + 290) x0,
    doc := "of a set of subsets of a set with an additive action of an additive group: a partition into blocks (Mathlib `AddAction.IsBlockSystem`)" },
  { phrase := phrase!"group-filter-basic", prenominal := false, ty := (SP ⟶ .prop),
    pred := close <| lamT (SP ⟶ .prop) (fun _ => tt) fun x0 => k1 (C0 + 291) x0,
    doc := "of a set of subsets of a group: a filter basis (not empty, with a member inside the intersection of any two) of neighbourhoods of the neutral element for a compatible topology: every member contains `1`, contains `V V` and the inverses of some member `V`, and its conjugates contain members (Mathlib `GroupFilterBasis`, some such structure with these sets)" },
  { phrase := phrase!"additive-group-filter-basic", prenominal := false, ty := (SP ⟶ .prop),
    pred := close <| lamT (SP ⟶ .prop) (fun _ => tt) fun x0 => k1 (C0 + 292) x0,
    doc := "of a set of subsets of an additive group: a filter basis (not empty, with a member inside the intersection of any two) of neighbourhoods of the neutral element for a compatible topology: every member contains `0`, contains `V + V` and the negatives of some member `V`, and its conjugates contain members (Mathlib `AddGroupFilterBasis`, some such structure with these sets)" },
  { phrase := phrase!"ring-filter-basic", prenominal := false, ty := (SP ⟶ .prop),
    pred := close <| lamT (SP ⟶ .prop) (fun _ => tt) fun x0 => k1 (C0 + 293) x0,
    doc := "of a set of subsets of a ring: a filter basis (not empty, with a member inside the intersection of any two) of neighbourhoods of the neutral element for a compatible topology: an additive group filter basis whose members contain `V V` for some member `V`, and whose preimages under the multiplications by an element contain members (Mathlib `RingFilterBasis`, some such structure with these sets)" },
  { phrase := phrase!"module-structured over $v$", prenominal := false, ty := P,
    pred := close <| lamT Q (fun _ => tt) fun m => lamT P (fun _ => tt) fun x => kk2 (C0 + 232) m x,
    doc := "of an object `X` of a category acted on from the left by a monoidal category and an object `M` of the latter: `M` is a monoid object and there is an action `M ⊙ₗ X ⟶ X` of the monoid object `M` that is unital and associative (Mathlib `∃ _ : CategoryTheory.MonObj M, Nonempty (CategoryTheory.ModObj M X)`)" },
  { phrase := phrase!"additively module-structured over $v$", prenominal := false, ty := P,
    pred := close <| lamT Q (fun _ => tt) fun m => lamT P (fun _ => tt) fun x => kk2 (C0 + 233) m x,
    doc := "of an object `X` of a category acted on from the left by a monoidal category and an object `M` of the latter: `M` is an additive monoid object and there is an action `M ⊙ₗ X ⟶ X` of the additive monoid object `M` that is unital and associative (Mathlib `∃ _ : CategoryTheory.AddMonObj M, Nonempty (CategoryTheory.AddModObj M X)`)" },
  { phrase := phrase!"functorial", prenominal := true, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun f => kk1 (C0 + 244) f,
    doc := "of a map of the objects of a category to those of another: it is the action on objects of a functor; some action on morphisms that preserves identities and composition exists (Mathlib `Nonempty (CategoryTheory.Functorial F)`)" },
  { phrase := phrase!"with a conical product", prenominal := false, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun v => app (lift (.constAt (C0 + 245) [P, Q, .par 2])) v,
    doc := "of a family of objects of an enriched ordinary category: it has a conical product (Mathlib `CategoryTheory.Enriched.HasConicalProduct V f`)" },
  { phrase := phrase!"canonically lying over $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun y => lamT P (fun _ => tt) fun x => k2 (C0 + 246) x y,
    doc := "of two objects of a category: a chosen morphism from the first to the second, the second being determined by the first: some such structure exists (Mathlib `Nonempty (CategoryTheory.CanonicallyOverClass X Y)`)" },
  { phrase := phrase!"towered over $v$ through $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun s => lamT P (fun _ => tt) fun y => lamT P (fun _ => tt) fun x => app (k2 (C0 + 247) x y) s,
    doc := "of three objects `X`, `S`, `Y` of a category: there are structure morphisms `X ⟶ Y`, `Y ⟶ S` and `X ⟶ S` that commute (Mathlib `CategoryTheory.IsOverTower X Y S`, for some structure morphisms)" },
  { phrase := phrase!"finite-nontrivial", prenominal := true, ty := SP,
    pred := close <| lamT SP (fun _ => tt) (k1 (C0 + 163)),
    doc := "of a subset: finite with at least two elements (Mathlib `Finset.Nontrivial`)" },
  { phrase := phrase!"uv-compressed along $v$ and $v$", prenominal := false, ty := SP,
    pred := close <| lamT P (fun _ => tt) fun u => lamT P (fun _ => tt) fun v => lamT SP (fun _ => tt) fun s => app (k2 (C0 + 171) u v) s,
    doc := "of a finite set of elements of a generalized Boolean algebra and two elements: its UV-compression along them is the set itself (Mathlib `UV.IsCompressed`)" },
  { phrase := phrase!"colex-initial at size $v$", prenominal := false, ty := (SP ⟶ .prop),
    pred := close <| lamT .real (fun _ => tt) fun r => lamT (SP ⟶ .prop) (fun _ => tt) fun c => k2 (C0 + 174) c r,
    doc := "of a set of subsets of a finite linearly ordered type and a natural number `r`: its members have `r` elements, and a set of `r` elements that is less in the colexicographic order than a member is a member (Mathlib `Finset.Colex.IsInitSeg`)" },
  { phrase := phrase!"uniform at $v$ between $v$ and $v$", prenominal := false, ty := GR,
    pred := close <| lamT .real (fun _ => tt) fun e => lamT SP (fun _ => tt) fun s => lamT SP (fun _ => tt) fun t => lamT GR (fun _ => tt) fun g => app (app (k2 (C0 + 181) g e) s) t,
    doc := "of a simple graph, a real number `ε` and two finite sets of vertices: subsets of them with at least an `ε`-th of their elements have an edge density within `ε` of that of the two sets (Mathlib `SimpleGraph.IsUniform`, over the real numbers)" },
  { phrase := phrase!"piecewise-translating on $v$ through $v$", prenominal := false, ty := (P ⟶ P),
    pred := close <| lamT SP (fun _ => tt) fun a => lamT SQ (fun _ => tt) fun s => lamT (P ⟶ P) (fun _ => tt) fun f => app (kk2 (C0 + 191) f a) s,
    doc := "of a map of a set with an action of a group to itself, a subset and a finite set of elements of the group: at each point of the subset the map acts as one of these elements (Mathlib `Equidecomp.IsDecompOn`; Mathlib asks for a scalar multiplication only)" },
  { phrase := phrase!"torsion-free-weighted", prenominal := true, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun w => app (lift (.constAt (C0 + 192) [P, Q, .par 2])) w,
    doc := "of a map into a module over a ring, the weights of variables: a scalar `n` with `n • w s = 0` for an index `s` is `0` (Mathlib `Finsupp.NonTorsionWeight R w`)" },
  { phrase := phrase!"collinear", prenominal := true, ty := SP,
    pred := close <| lamT SP (fun _ => tt) (k1 (C0 + 196)),
    doc := "of a subset of a real normed space: its points lie on one line: the span of their differences has dimension at most `1` (Mathlib `Collinear ℝ`; Mathlib has it for an affine space over a ring or field, three types: here the space is a real normed space as an affine space over itself)" },
  { phrase := phrase!"coplanar", prenominal := true, ty := SP,
    pred := close <| lamT SP (fun _ => tt) (k1 (C0 + 197)),
    doc := "of a subset of a real normed space: its points lie in one plane: the span of their differences has dimension at most `2` (Mathlib `Coplanar ℝ`; Mathlib has it for an affine space over a ring or field, three types: here the space is a real normed space as an affine space over itself)" },
  { phrase := phrase!"harmonic at $v$", prenominal := false, ty := PQ,
    pred := close <| lamT P (fun _ => tt) fun x => lamT PQ (fun _ => tt) fun f => kk2 (C0 + 220) f x,
    doc := "of a map from a real inner product space to a real normed space and a point: twice continuously differentiable at the point with Laplacian `0` near it (Mathlib `InnerProductSpace.HarmonicAt`). The space of the arguments is finite-dimensional: the statement is false where it is not." },
  { phrase := phrase!"harmonic near $v$", prenominal := false, ty := PQ,
    pred := close <| lamT SP (fun _ => tt) fun s => lamT PQ (fun _ => tt) fun f => kk2 (C0 + 221) f s,
    doc := "of a map from a real inner product space to a real normed space and a subset: harmonic at every point of the subset (Mathlib `InnerProductSpace.HarmonicOnNhd`). The space of the arguments is finite-dimensional: the statement is false where it is not." },
  { phrase := phrase!"closure-harmonic on $v$", prenominal := false, ty := PQ,
    pred := close <| lamT SP (fun _ => tt) fun s => lamT PQ (fun _ => tt) fun f => kk2 (C0 + 222) f s,
    doc := "of a map from a real inner product space to a real normed space and a subset: harmonic at every point of the subset and continuous on its closure (Mathlib `InnerProductSpace.HarmonicContOnCl`). The space of the arguments is finite-dimensional: the statement is false where it is not." },
  { phrase := phrase!"block-partitioning", prenominal := false, ty := (SP ⟶ .prop),
    pred := close <| lamT (SP ⟶ .prop) (fun _ => tt) (kk1 (C0 + 133)),
    doc := "of a set of subsets of a set with an action of a group: a partition into blocks (Mathlib `MulAction.IsBlockSystem`)" },
  { phrase := phrase!"countably separated under $v$", prenominal := false, ty := SP,
    pred := close <| lamT (SP ⟶ .prop) (fun _ => tt) fun c => lamT SP (fun _ => tt) fun s => k2 (C0 + 134) c s,
    doc := "of a subset and a set of subsets: countably many of the latter separate the points of the subset (Mathlib `HasCountableSeparatingOn`)" },
  { phrase := phrase!"scott-continuous along $v$", prenominal := false, ty := PQ,
    pred := close <| lamT (SP ⟶ .prop) (fun _ => tt) fun c => lamT PQ (fun _ => tt) fun f => kk2 (C0 + 135) c f,
    doc := "of a map between preordered sets and a set of subsets: it preserves the least upper bounds of the nonempty directed sets among them (Mathlib `ScottContinuousOn`)" },
  { phrase := phrase!"elliptic along the integers", prenominal := false, ty := (.real ⟶ P),
    pred := close <| lamT (.real ⟶ P) (fun _ => tt) (k1 (C0 + 138)),
    doc := "of a sequence in a commutative ring indexed by the integers: it satisfies the elliptic relation `W(m+n) W(m-n) W(r)^2 = …` for all integers (Mathlib `IsEllipticSequence`, of the values at the integers)" },
  { phrase := phrase!"elliptic-divisible along the integers", prenominal := false, ty := (.real ⟶ P),
    pred := close <| lamT (.real ⟶ P) (fun _ => tt) (k1 (C0 + 139)),
    doc := "of a sequence in a commutative ring indexed by the integers: an elliptic sequence with `W(m)` dividing `W(n)` whenever `m` divides `n` (Mathlib `IsEllipticDvdSequence`, of the values at the integers)" },
  { phrase := phrase!"shattered by $v$", prenominal := false, ty := SP,
    pred := close <| lamT (SP ⟶ .prop) (fun _ => tt) fun c => lamT SP (fun _ => tt) fun s => k2 (C0 + 112) c s,
    doc := "of a subset of a finite type and a set of subsets: every subset of it is its intersection with a member (Mathlib `Finset.Shatters`)" },
  { phrase := phrase!"primitive recursive", prenominal := true, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun f => kk1 (C0 + 91) f,
    doc := "of a map between primcodable types: through the encodings it is a primitive recursive function of natural numbers (Mathlib `Primrec`)" },
  { phrase := phrase!"computable", prenominal := true, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun f => kk1 (C0 + 92) f,
    doc := "of a map between primcodable types: through the encodings it is a computable function of natural numbers (Mathlib `Computable`)" },
  { phrase := phrase!"primitive recursively decidable", prenominal := true, ty := SP,
    pred := close <| lamT SP (fun _ => tt) fun s => k1 (C0 + 93) s,
    doc := "of a subset of a primcodable type: its indicator is primitive recursive (Mathlib `PrimrecPred`)" },
  { phrase := phrase!"computably decidable", prenominal := true, ty := SP,
    pred := close <| lamT SP (fun _ => tt) fun s => k1 (C0 + 94) s,
    doc := "of a subset of a primcodable type: its indicator is computable (Mathlib `ComputablePred`)" },
  { phrase := phrase!"jointly primitive recursive", prenominal := true, ty := P ⟶ (Q ⟶ .par 2),
    pred := close <| lamT (P ⟶ (Q ⟶ .par 2)) (fun _ => tt) fun f => app (lift (.constAt (C0 + 95) [P, Q, .par 2])) f,
    doc := "of a map of two arguments between primcodable types, a family of maps: as a map of the pair of its two arguments it is primitive recursive (Mathlib `Primrec₂`)" },
  { phrase := phrase!"jointly computable", prenominal := true, ty := P ⟶ (Q ⟶ .par 2),
    pred := close <| lamT (P ⟶ (Q ⟶ .par 2)) (fun _ => tt) fun f => app (lift (.constAt (C0 + 96) [P, Q, .par 2])) f,
    doc := "of a map of two arguments between primcodable types, a family of maps: as a map of the pair of its two arguments it is computable (Mathlib `Computable₂`)" },
  { phrase := phrase!"primitive recursively decidable as a relation", prenominal := false, ty := P ⟶ SQ,
    pred := close <| lamT (P ⟶ SQ) (fun _ => tt) fun r => kk1 (C0 + 97) r,
    doc := "of a relation between two primcodable types: its indicator on pairs is primitive recursive (Mathlib `PrimrecRel`)" },
  { phrase := phrase!"jointly injective", prenominal := true, ty := P ⟶ (Q ⟶ .par 2),
    pred := close <| lamT (P ⟶ (Q ⟶ .par 2)) (fun _ => tt) fun f => app (lift (.constAt (C0 + 98) [P, Q, .par 2])) f,
    doc := "of a map of two arguments, a family of maps: equal values are taken only at equal pairs of arguments (Mathlib `Function.Injective2`)" },
  { phrase := phrase!"jointly uniformly continuous", prenominal := true, ty := P ⟶ (Q ⟶ .par 2),
    pred := close <| lamT (P ⟶ (Q ⟶ .par 2)) (fun _ => tt) fun f => app (lift (.constAt (C0 + 100) [P, Q, .par 2])) f,
    doc := "of a map of two arguments between uniform spaces, a family of maps: uniformly continuous on the product (Mathlib `UniformContinuous₂`)" },
  { phrase := phrase!"exact before $v$", prenominal := false, ty := PQ,
    pred := close <| lamT (Q ⟶ .par 2) (fun _ => tt) fun g => lamT PQ (fun _ => tt) fun f => app2 (lift (.constAt (C0 + 101) [P, Q, .par 2])) f g,
    doc := "of two maps, the second from the target of the first: the image of the first is the set that the second takes to the neutral element (Mathlib `Function.Exact`)" },
  { phrase := phrase!"multiplicatively exact before $v$", prenominal := false, ty := PQ,
    pred := close <| lamT (Q ⟶ .par 2) (fun _ => tt) fun g => lamT PQ (fun _ => tt) fun f => app2 (lift (.constAt (C0 + 102) [P, Q, .par 2])) f g,
    doc := "of two maps, the second from the target of the first: the image of the first is the set that the second takes to the neutral element (Mathlib `Function.MulExact`)" },
  { phrase := phrase!"left-total", prenominal := true, ty := P ⟶ SQ,
    pred := close <| lamT (P ⟶ SQ) (fun _ => tt) fun r => kk1 (C0 + 53) r,
    doc := "of a relation between two types: every element of the first type is related to some element of the second (Mathlib `Relator.LeftTotal`)" },
  { phrase := phrase!"right-total", prenominal := true, ty := P ⟶ SQ,
    pred := close <| lamT (P ⟶ SQ) (fun _ => tt) fun r => kk1 (C0 + 54) r,
    doc := "of a relation between two types: every element of the second type is related to by some element of the first (Mathlib `Relator.RightTotal`)" },
  { phrase := phrase!"bitotal", prenominal := true, ty := P ⟶ SQ,
    pred := close <| lamT (P ⟶ SQ) (fun _ => tt) fun r => kk1 (C0 + 55) r,
    doc := "of a relation between two types: left-total and right-total (Mathlib `Relator.BiTotal`)" },
  { phrase := phrase!"left-unique", prenominal := true, ty := P ⟶ SQ,
    pred := close <| lamT (P ⟶ SQ) (fun _ => tt) fun r => kk1 (C0 + 56) r,
    doc := "of a relation between two types: two elements related to the same element are equal (Mathlib `Relator.LeftUnique`)" },
  { phrase := phrase!"right-unique", prenominal := true, ty := P ⟶ SQ,
    pred := close <| lamT (P ⟶ SQ) (fun _ => tt) fun r => kk1 (C0 + 57) r,
    doc := "of a relation between two types: an element is related to at most one element (Mathlib `Relator.RightUnique`)" },
  { phrase := phrase!"biunique", prenominal := true, ty := P ⟶ SQ,
    pred := close <| lamT (P ⟶ SQ) (fun _ => tt) fun r => kk1 (C0 + 58) r,
    doc := "of a relation between two types: left-unique and right-unique (Mathlib `Relator.BiUnique`)" },
  { phrase := phrase!"extent-closed under $v$", prenominal := false, ty := SP,
    pred := close <| lamT (P ⟶ SQ) (fun _ => tt) fun r => lamT SP (fun _ => tt) fun s => kk2 (C0 + 61) r s,
    doc := "of a set of elements of the first type and a relation between two types: the lower polar of a set (Mathlib `Order.IsExtent`)" },
  { phrase := phrase!"intent-closed under $v$", prenominal := false, ty := SQ,
    pred := close <| lamT (P ⟶ SQ) (fun _ => tt) fun r => lamT SQ (fun _ => tt) fun t => kk2 (C0 + 62) r t,
    doc := "of a set of elements of the second type and a relation between two types: the upper polar of a set (Mathlib `Order.IsIntent`)" },
  { phrase := phrase!"semicontinuous as a relation", prenominal := false, ty := P ⟶ SQ,
    pred := close <| lamT (P ⟶ SQ) (fun _ => tt) fun r => app (kk (C0 + 63)) r,
    doc := "of a relation from a topological space to a type: for every `y`, the points related to `y` are an open set (Mathlib `Semicontinuous`)" },
  { phrase := phrase!"semicontinuous as a relation at $v$", prenominal := false, ty := P ⟶ SQ,
    pred := close <| lamT P (fun _ => tt) fun x => lamT (P ⟶ SQ) (fun _ => tt) fun r => app2 (kk (C0 + 64)) r x,
    doc := "of a relation from a topological space to a type and a point: for every `y` related to by the point, the points near it are related to `y` (Mathlib `SemicontinuousAt`)" },
  { phrase := phrase!"semicontinuous as a relation on $v$", prenominal := false, ty := P ⟶ SQ,
    pred := close <| lamT SP (fun _ => tt) fun a => lamT (P ⟶ SQ) (fun _ => tt) fun r => app2 (kk (C0 + 65)) r a,
    doc := "of a relation from a topological space to a type and a set: semicontinuous along the set at each of its points (Mathlib `SemicontinuousOn`)" },
  { phrase := phrase!"semicontinuous as a relation at $v$ within $v$", prenominal := false, ty := P ⟶ SQ,
    pred := close <| lamT P (fun _ => tt) fun x => lamT SP (fun _ => tt) fun a => lamT (P ⟶ SQ) (fun _ => tt) fun r => app (app2 (kk (C0 + 66)) r a) x,
    doc := "of a relation from a topological space to a type, a set and a point: semicontinuous at the point along the set (Mathlib `SemicontinuousWithinAt`)" },
  { phrase := phrase!"composition-commuting along $v$", prenominal := false, ty := P ⟶ P,
    pred := close <| lamT (P ⟶ P) (fun _ => tt) fun g => lamT (P ⟶ P) (fun _ => tt) fun f => k2 (C0 + 67) f g,
    doc := "of two maps of a type to itself: `f (g x) = g (f x)` for every `x` (Mathlib `Function.Commute`)" },
  { phrase := phrase!"cycle-equivalent to $v$ under $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun y => lamT (P ⟶ P) (fun _ => tt) fun f => lamT P (fun _ => tt) fun x => app (k2 (C0 + 68) f x) y,
    doc := "of two points and a bijection of their type: an integer power of the bijection takes the one to the other (Mathlib `Equiv.Perm.SameCycle`)" },
  { phrase := phrase!"permutation-disjoint from $v$", prenominal := false, ty := P ⟶ P,
    pred := close <| lamT (P ⟶ P) (fun _ => tt) fun g => lamT (P ⟶ P) (fun _ => tt) fun f => k2 (C0 + 69) f g,
    doc := "of two bijections of a type: every point is fixed by one of them (Mathlib `Equiv.Perm.Disjoint`)" },
  { phrase := phrase!"cyclic on $v$", prenominal := false, ty := P ⟶ P,
    pred := close <| lamT SP (fun _ => tt) fun s => lamT (P ⟶ P) (fun _ => tt) fun f => k2 (C0 + 70) f s,
    doc := "of a bijection of a type and a set: it maps the set onto itself and every two points of the set are in one cycle (Mathlib `Equiv.Perm.IsCycleOn`)" },
  { phrase := phrase!"three-cyclic", prenominal := true, ty := P ⟶ P,
    pred := close <| lamT (P ⟶ P) (fun _ => tt) fun f => k1 (C0 + 71) f,
    doc := "of a bijection of a finite type: a cycle of three points that fixes the others (Mathlib `Equiv.Perm.IsThreeCycle`)" },
  { phrase := phrase!"equicontinuous", prenominal := true, ty := P ⟶ (Q ⟶ .par 2),
    pred := close <| lamT (P ⟶ (Q ⟶ .par 2)) (fun _ => tt) fun f => app (lift (.constAt (C0 + 73) [P, Q, .par 2])) f,
    doc := "of a family of maps from a topological space to a uniform space: at every point, all members are within a given entourage of their value on one neighbourhood (Mathlib `Equicontinuous`)" },
  { phrase := phrase!"equicontinuous at $v$", prenominal := false, ty := P ⟶ (Q ⟶ .par 2),
    pred := close <| lamT Q (fun _ => tt) fun x => lamT (P ⟶ (Q ⟶ .par 2)) (fun _ => tt) fun f => app2 (lift (.constAt (C0 + 74) [P, Q, .par 2])) f x,
    doc := "of a family of maps from a topological space to a uniform space and a point (Mathlib `EquicontinuousAt`)" },
  { phrase := phrase!"equicontinuous on $v$", prenominal := false, ty := P ⟶ (Q ⟶ .par 2),
    pred := close <| lamT SQ (fun _ => tt) fun a => lamT (P ⟶ (Q ⟶ .par 2)) (fun _ => tt) fun f => app2 (lift (.constAt (C0 + 75) [P, Q, .par 2])) f a,
    doc := "of a family of maps from a topological space to a uniform space and a set: equicontinuous along the set at each of its points (Mathlib `EquicontinuousOn`)" },
  { phrase := phrase!"equicontinuous at $v$ within $v$", prenominal := false, ty := P ⟶ (Q ⟶ .par 2),
    pred := close <| lamT Q (fun _ => tt) fun x => lamT SQ (fun _ => tt) fun a => lamT (P ⟶ (Q ⟶ .par 2)) (fun _ => tt) fun f => app (app2 (lift (.constAt (C0 + 76) [P, Q, .par 2])) f a) x,
    doc := "of a family of maps from a topological space to a uniform space, a set and a point (Mathlib `EquicontinuousWithinAt`)" },
  { phrase := phrase!"uniformly equicontinuous", prenominal := true, ty := P ⟶ (Q ⟶ .par 2),
    pred := close <| lamT (P ⟶ (Q ⟶ .par 2)) (fun _ => tt) fun f => app (lift (.constAt (C0 + 77) [P, Q, .par 2])) f,
    doc := "of a family of maps between uniform spaces: for every entourage of the target one entourage of the source serves all members (Mathlib `UniformEquicontinuous`)" },
  { phrase := phrase!"uniformly equicontinuous on $v$", prenominal := false, ty := P ⟶ (Q ⟶ .par 2),
    pred := close <| lamT SQ (fun _ => tt) fun a => lamT (P ⟶ (Q ⟶ .par 2)) (fun _ => tt) fun f => app2 (lift (.constAt (C0 + 78) [P, Q, .par 2])) f a,
    doc := "of a family of maps between uniform spaces and a set: uniformly equicontinuous along the set (Mathlib `UniformEquicontinuousOn`)" },
  { phrase := phrase!"with uniform sum $v$ on $v$", prenominal := false, ty := P ⟶ (Q ⟶ .par 2),
    pred := close <| lamT (Q ⟶ .par 2) (fun _ => tt) fun g => lamT SQ (fun _ => tt) fun a => lamT (P ⟶ (Q ⟶ .par 2)) (fun _ => tt) fun f => app (app2 (lift (.constAt (C0 + 79) [P, Q, .par 2])) f g) a,
    doc := "of a family of maps into a commutative monoid with a uniform structure (read where it is an additive commutative monoid, or a commutative ring for products), a map and a set: the finite partial sums converge to the map uniformly on the set (Mathlib `HasSumUniformlyOn`)" },
  { phrase := phrase!"with uniform sum $v$", prenominal := false, ty := P ⟶ (Q ⟶ .par 2),
    pred := close <| lamT (Q ⟶ .par 2) (fun _ => tt) fun g => lamT (P ⟶ (Q ⟶ .par 2)) (fun _ => tt) fun f => app2 (lift (.constAt (C0 + 80) [P, Q, .par 2])) f g,
    doc := "of a family of maps into a commutative monoid with a uniform structure (read where it is an additive commutative monoid, or a commutative ring for products), a map: the finite partial sums converge to the map uniformly (Mathlib `HasSumUniformly`)" },
  { phrase := phrase!"uniformly summable on $v$", prenominal := false, ty := P ⟶ (Q ⟶ .par 2),
    pred := close <| lamT SQ (fun _ => tt) fun a => lamT (P ⟶ (Q ⟶ .par 2)) (fun _ => tt) fun f => app2 (lift (.constAt (C0 + 81) [P, Q, .par 2])) f a,
    doc := "of a family of maps into a commutative monoid with a uniform structure and a set: it has a uniform sum on the set (Mathlib `SummableUniformlyOn`)" },
  { phrase := phrase!"with locally uniform sum $v$ on $v$", prenominal := false, ty := P ⟶ (Q ⟶ .par 2),
    pred := close <| lamT (Q ⟶ .par 2) (fun _ => tt) fun g => lamT SQ (fun _ => tt) fun a => lamT (P ⟶ (Q ⟶ .par 2)) (fun _ => tt) fun f => app (app2 (lift (.constAt (C0 + 82) [P, Q, .par 2])) f g) a,
    doc := "of a family of maps into a commutative monoid with a uniform structure (read where it is an additive commutative monoid, or a commutative ring for products), a map and a set of a topological space: the finite partial sums converge to the map locally uniformly on the set (Mathlib `HasSumLocallyUniformlyOn`)" },
  { phrase := phrase!"with locally uniform sum $v$", prenominal := false, ty := P ⟶ (Q ⟶ .par 2),
    pred := close <| lamT (Q ⟶ .par 2) (fun _ => tt) fun g => lamT (P ⟶ (Q ⟶ .par 2)) (fun _ => tt) fun f => app2 (lift (.constAt (C0 + 83) [P, Q, .par 2])) f g,
    doc := "of a family of maps into a commutative monoid with a uniform structure (read where it is an additive commutative monoid, or a commutative ring for products), a map on a topological space: the finite partial sums converge to the map locally uniformly (Mathlib `HasSumLocallyUniformly`)" },
  { phrase := phrase!"locally uniformly summable on $v$", prenominal := false, ty := P ⟶ (Q ⟶ .par 2),
    pred := close <| lamT SQ (fun _ => tt) fun a => lamT (P ⟶ (Q ⟶ .par 2)) (fun _ => tt) fun f => app2 (lift (.constAt (C0 + 84) [P, Q, .par 2])) f a,
    doc := "of a family of maps from a topological space into a commutative monoid with a uniform structure and a set: it has a locally uniform sum on the set (Mathlib `SummableLocallyUniformlyOn`)" },
  { phrase := phrase!"with uniform product $v$ on $v$", prenominal := false, ty := P ⟶ (Q ⟶ .par 2),
    pred := close <| lamT (Q ⟶ .par 2) (fun _ => tt) fun g => lamT SQ (fun _ => tt) fun a => lamT (P ⟶ (Q ⟶ .par 2)) (fun _ => tt) fun f => app (app2 (lift (.constAt (C0 + 85) [P, Q, .par 2])) f g) a,
    doc := "of a family of maps into a commutative monoid with a uniform structure (read where it is an additive commutative monoid, or a commutative ring for products), a map and a set: the finite partial products converge to the map uniformly on the set (Mathlib `HasProdUniformlyOn`)" },
  { phrase := phrase!"with uniform product $v$", prenominal := false, ty := P ⟶ (Q ⟶ .par 2),
    pred := close <| lamT (Q ⟶ .par 2) (fun _ => tt) fun g => lamT (P ⟶ (Q ⟶ .par 2)) (fun _ => tt) fun f => app2 (lift (.constAt (C0 + 86) [P, Q, .par 2])) f g,
    doc := "of a family of maps into a commutative monoid with a uniform structure (read where it is an additive commutative monoid, or a commutative ring for products), a map: the finite partial products converge to the map uniformly (Mathlib `HasProdUniformly`)" },
  { phrase := phrase!"uniformly multipliable on $v$", prenominal := false, ty := P ⟶ (Q ⟶ .par 2),
    pred := close <| lamT SQ (fun _ => tt) fun a => lamT (P ⟶ (Q ⟶ .par 2)) (fun _ => tt) fun f => app2 (lift (.constAt (C0 + 87) [P, Q, .par 2])) f a,
    doc := "of a family of maps into a commutative monoid with a uniform structure and a set: it has a uniform product on the set (Mathlib `MultipliableUniformlyOn`)" },
  { phrase := phrase!"with locally uniform product $v$ on $v$", prenominal := false, ty := P ⟶ (Q ⟶ .par 2),
    pred := close <| lamT (Q ⟶ .par 2) (fun _ => tt) fun g => lamT SQ (fun _ => tt) fun a => lamT (P ⟶ (Q ⟶ .par 2)) (fun _ => tt) fun f => app (app2 (lift (.constAt (C0 + 88) [P, Q, .par 2])) f g) a,
    doc := "of a family of maps into a commutative monoid with a uniform structure (read where it is an additive commutative monoid, or a commutative ring for products), a map and a set of a topological space: the finite partial products converge to the map locally uniformly on the set (Mathlib `HasProdLocallyUniformlyOn`)" },
  { phrase := phrase!"with locally uniform product $v$", prenominal := false, ty := P ⟶ (Q ⟶ .par 2),
    pred := close <| lamT (Q ⟶ .par 2) (fun _ => tt) fun g => lamT (P ⟶ (Q ⟶ .par 2)) (fun _ => tt) fun f => app2 (lift (.constAt (C0 + 89) [P, Q, .par 2])) f g,
    doc := "of a family of maps into a commutative monoid with a uniform structure (read where it is an additive commutative monoid, or a commutative ring for products), a map on a topological space: the finite partial products converge to the map locally uniformly (Mathlib `HasProdLocallyUniformly`)" },
  { phrase := phrase!"locally uniformly multipliable on $v$", prenominal := false, ty := P ⟶ (Q ⟶ .par 2),
    pred := close <| lamT SQ (fun _ => tt) fun a => lamT (P ⟶ (Q ⟶ .par 2)) (fun _ => tt) fun f => app2 (lift (.constAt (C0 + 90) [P, Q, .par 2])) f a,
    doc := "of a family of maps from a topological space into a commutative monoid with a uniform structure and a set: it has a locally uniform product on the set (Mathlib `MultipliableLocallyUniformlyOn`)" },
  { phrase := phrase!"dually paired to $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun y => lamT P (fun _ => tt) fun x => k2 (C0 + 38) x y,
    doc := "of two objects of a monoidal category: an evaluation and a coevaluation that make the second a right dual of the first: some such structure exists (Mathlib `Nonempty (CategoryTheory.ExactPairing X Y)`)" },
  { phrase := phrase!"lying over $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun y => lamT P (fun _ => tt) fun x => k2 (C0 + 39) x y,
    doc := "of two objects of a category: a chosen morphism from the first to the second: some such structure exists (Mathlib `Nonempty (CategoryTheory.OverClass X Y)`)" },
  { phrase := phrase!"multiplicatively graded", prenominal := true, ty := P ⟶ SQ,
    pred := close <| lamT (P ⟶ SQ) (fun _ => tt) fun a => kk1 (C0 + 40) a,
    doc := "of a family of additive submonoids of a ring indexed by an additive monoid: `1` is in the member at `0`, and the product of elements of the members at `i` and `j` is in the member at `i + j` (Mathlib `SetLike.GradedMonoid`, of the additive submonoids with these elements)" },
  { phrase := phrase!"unit-graded", prenominal := true, ty := P ⟶ SQ,
    pred := close <| lamT (P ⟶ SQ) (fun _ => tt) fun a => kk1 (C0 + 41) a,
    doc := "of a family of additive submonoids of a ring indexed by an additive monoid: `1` is in the member at `0` (Mathlib `SetLike.GradedOne`, of the additive submonoids with these elements)" },
  { phrase := phrase!"product-graded", prenominal := true, ty := P ⟶ SQ,
    pred := close <| lamT (P ⟶ SQ) (fun _ => tt) fun a => kk1 (C0 + 42) a,
    doc := "of a family of additive submonoids of a ring indexed by an additive monoid: the product of elements of the members at `i` and `j` is in the member at `i + j` (Mathlib `SetLike.GradedMul`, of the additive submonoids with these elements)" },
  { phrase := phrase!"ring-grading", prenominal := true, ty := P ⟶ SQ,
    pred := close <| lamT (P ⟶ SQ) (fun _ => tt) fun a => kk1 (C0 + 43) a,
    doc := "of a family of additive submonoids of a ring indexed by an additive monoid: a grading of the ring, multiplicatively graded and every element is uniquely a finite sum of elements of the members (Mathlib `GradedRing`, of the additive submonoids with these elements)" },
  { phrase := phrase!"decomposing", prenominal := true, ty := P ⟶ SQ,
    pred := close <| lamT (P ⟶ SQ) (fun _ => tt) fun a => kk1 (C0 + 44) a,
    doc := "of a family of additive submonoids of an additive abelian group indexed by a type: every element is uniquely a finite sum of elements of the members (Mathlib `DirectSum.Decomposition`, of the additive submonoids with these elements)" },
  { phrase := phrase!"homogeneous at $v$", prenominal := false, ty := P ⟶ SQ,
    pred := close <| lamT Q (fun _ => tt) fun a => lamT (P ⟶ SQ) (fun _ => tt) fun fam => kk2 (C0 + 45) fam a,
    doc := "of an element of a ring and a family of additive submonoids: the element is in one of the members (Mathlib `SetLike.IsHomogeneousElem`)" },
  { phrase := phrase!"selecting from $v$ on $v$", prenominal := false, ty := PQ,
    pred := close <| lamT (P ⟶ SQ) (fun _ => tt) fun t => lamT SP (fun _ => tt) fun s => lamT PQ (fun _ => tt) fun f => app (kk2 (C0 + 46) f t) s,
    doc := "of a map, a family of subsets of its target and a set of indices: the value at every index of the set is in the member there (Mathlib `f ∈ Set.pi s t`, for a family of subsets of one type)" },
  { phrase := phrase!"pointwise strictly below $v$", prenominal := false, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun g => lamT PQ (fun _ => tt) fun f => kk2 (C0 + 47) f g,
    doc := "of two maps into a type with `<`: the first is less at every index (Mathlib `StrongLT`, for maps into one type)" },
  relationAdj phrase!"corner-free" (k1 (C0 + 50)) "of a set of pairs of an additive commutative monoid, given as a relation: it contains no three points `(x, y)`, `(x + d, y)`, `(x, y + d)` with `d ≠ 0` (Mathlib `IsCornerFree`)",
  { phrase := phrase!"divisibility-preserving", prenominal := true, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun f => kk1 (C0 + 18) f,
    doc := "of a map between monoids: `a ∣ b` gives `f a ∣ f b` (Mathlib `IsDvdSequence`)" },
  { phrase := phrase!"similar as a family to $v$", prenominal := false, ty := PQ,
    pred := close <| lamT (P ⟶ .par 2) (fun _ => tt) fun w => lamT PQ (fun _ => tt) fun v => app2 (lift (.constAt (C0 + 19) [P, Q, .par 2])) v w,
    doc := "of two families with the same indices in two pseudometric spaces: the distances between the members of the one are a fixed positive multiple of those of the other (Mathlib `Similar`)" },
  { phrase := phrase!"congruent as a family to $v$", prenominal := false, ty := PQ,
    pred := close <| lamT (P ⟶ .par 2) (fun _ => tt) fun w => lamT PQ (fun _ => tt) fun v => app2 (lift (.constAt (C0 + 20) [P, Q, .par 2])) v w,
    doc := "of two families with the same indices in two pseudometric spaces: the distances between the members of the one are those of the other (Mathlib `Congruent`)" },
  { phrase := phrase!"strongly concave on $v$ with modulus $v$", prenominal := false, ty := P ⟶ .real,
    pred := close <| lamT SP (fun _ => tt) fun a => lamT .real (fun _ => tt) fun m => lamT (P ⟶ .real) (fun _ => tt) fun f => app (k2 (C0 + 24) f a) m,
    doc := "of a real function on a real normed space, a set and a number `m`: `f` plus `m/2` times the square of the norm is concave on the set (Mathlib `StrongConcaveOn s m f`)" },
  { phrase := phrase!"combination-preserving", prenominal := true, ty := PQ,
    pred := close <| lamT PQ (fun _ => tt) fun f => kk1 (C0 + 6) f,
    doc := "of a map between real convex spaces: it takes convex combinations to convex combinations (Mathlib `Convexity.IsAffineMap ℝ`)" },
  { phrase := phrase!"star-shaped around $v$", prenominal := false, ty := SP,
    pred := close <| lamT P (fun _ => tt) fun x => lamT SP (fun _ => tt) fun a => k2 (C0 + 8) x a,
    doc := "of a subset of a real convex space and a point: the convex combinations of the point with the points of the set are in the set (Mathlib `Convexity.IsStarConvexSet ℝ`)" },
  { phrase := phrase!"sl2-related to $v$ and $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun e => lamT P (fun _ => tt) fun f => lamT P (fun _ => tt) fun h => app (k2 (C0 + 9) h e) f,
    doc := "of three elements `h`, `e`, `f` of a Lie ring: `[e, f] = h`, `[h, e] = 2 e`, `[h, f] = -2 f`, and `e`, `f` are not zero (Mathlib `IsSl2Triple h e f`)" },
  { phrase := phrase!"ring-quotient related to $v$ by $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun y => lamT RP (fun _ => tt) fun r => lamT P (fun _ => tt) fun x => app (k2 (C0 + 10) r x) y,
    doc := "of two elements and a relation: they are related by the relation closed under addition and multiplication on both sides, whose quotient is the quotient ring by the relation (Mathlib `RingQuot.Rel`)" },
  { phrase := phrase!"ring-congruent to $v$ by $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun y => lamT RP (fun _ => tt) fun r => lamT P (fun _ => tt) fun x => app (k2 (C0 + 11) r x) y,
    doc := "of two elements and a relation: they are related by the least ring congruence that contains the relation (Mathlib `RingConGen.Rel`)" },
  { phrase := phrase!"congruent to $v$ by $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun y => lamT RP (fun _ => tt) fun r => lamT P (fun _ => tt) fun x => app (k2 (C0 + 12) r x) y,
    doc := "of two elements and a relation: they are related by the least congruence of the multiplication that contains the relation (Mathlib `ConGen.Rel`)" },
  { phrase := phrase!"additively congruent to $v$ by $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun y => lamT RP (fun _ => tt) fun r => lamT P (fun _ => tt) fun x => app (k2 (C0 + 13) r x) y,
    doc := "of two elements and a relation: they are related by the least congruence of the addition that contains the relation (Mathlib `AddConGen.Rel`)" },
  { phrase := phrase!"reachable by a path from $v$", prenominal := false, ty := P,
    pred := close <| lamT P (fun _ => tt) fun a => lamT P (fun _ => tt) fun x => k2 (C0 + 0) a x,
    doc := "of two vertices of a quiver: there is a path from the second to the first (Mathlib `Quiver.Reachable`)" },
  { phrase := phrase!"equicontinuous", prenominal := true, ty := (PQ ⟶ .prop),
    pred := close <| lamT (PQ ⟶ .prop) (fun _ => tt) (kk1 (C0 + 125)),
    doc := "of a set of maps from a topological space to a uniform space: its maps, as a family indexed by the set, are equicontinuous (Mathlib `Set.Equicontinuous`)" },
  { phrase := phrase!"equicontinuous at $v$", prenominal := false, ty := (PQ ⟶ .prop),
    pred := close <| lamT P (fun _ => tt) fun x => lamT (PQ ⟶ .prop) (fun _ => tt) fun h => kk2 (C0 + 126) h x,
    doc := "of a set of maps from a topological space to a uniform space and a point (Mathlib `Set.EquicontinuousAt`)" },
  { phrase := phrase!"equicontinuous on $v$", prenominal := false, ty := (PQ ⟶ .prop),
    pred := close <| lamT SP (fun _ => tt) fun a => lamT (PQ ⟶ .prop) (fun _ => tt) fun h => kk2 (C0 + 127) h a,
    doc := "of a set of maps from a topological space to a uniform space and a subset: equicontinuous along the subset at each of its points (Mathlib `Set.EquicontinuousOn`)" },
  { phrase := phrase!"equicontinuous at $v$ within $v$", prenominal := false, ty := (PQ ⟶ .prop),
    pred := close <| lamT P (fun _ => tt) fun x => lamT SP (fun _ => tt) fun a => lamT (PQ ⟶ .prop) (fun _ => tt) fun h => app (kk2 (C0 + 128) h x) a,
    doc := "of a set of maps from a topological space to a uniform space, a point and a subset: equicontinuous at the point along the subset (Mathlib `Set.EquicontinuousWithinAt`)" },
  { phrase := phrase!"uniformly equicontinuous", prenominal := true, ty := (PQ ⟶ .prop),
    pred := close <| lamT (PQ ⟶ .prop) (fun _ => tt) (kk1 (C0 + 129)),
    doc := "of a set of maps between uniform spaces: its maps, as a family indexed by the set, are uniformly equicontinuous (Mathlib `Set.UniformEquicontinuous`)" },
  { phrase := phrase!"uniformly equicontinuous on $v$", prenominal := false, ty := (PQ ⟶ .prop),
    pred := close <| lamT SP (fun _ => tt) fun a => lamT (PQ ⟶ .prop) (fun _ => tt) fun h => kk2 (C0 + 130) h a,
    doc := "of a set of maps between uniform spaces and a subset: uniformly equicontinuous along the subset (Mathlib `Set.UniformEquicontinuousOn`)" },
  { phrase := phrase!"point-separating", prenominal := true, ty := (PQ ⟶ .prop),
    pred := close <| lamT (PQ ⟶ .prop) (fun _ => tt) (kk1 (C0 + 131)),
    doc := "of a set of maps: two different points have different values under one of its maps (Mathlib `Set.SeparatesPoints`)" }
]
-- «SegA: notions»
def notions : List Notion := [
  { name := phrase!"functional calculus value of $v$ at $v$", ty := (.real ⟶ .real) ⟶ P ⟶ P, value := .constAt (C0 + 431) [P],
    doc := "of a real function and an element of a real topological star algebra with selfadjoint functional calculus: the function applied to the element by the continuous functional calculus, `0` where the element is not self-adjoint or the function is not continuous on its spectrum (Mathlib `cfc`, over the real numbers)" },
  { name := phrase!"nonunital functional calculus value of $v$ at $v$", ty := (.real ⟶ .real) ⟶ P ⟶ P, value := .constAt (C0 + 432) [P],
    doc := "of a real function and an element of a non-unital C*-algebra with selfadjoint nonunital functional calculus: the function applied to the element by the non-unital continuous functional calculus, `0` where the element is not self-adjoint or the function is not continuous on its quasispectrum or does not vanish at `0` (Mathlib `cfcₙ`, over the real numbers)" },
  { name := phrase!"scalar power series sum of $v$ at $v$", ty := (.real ⟶ Q) ⟶ P ⟶ P, value := .constAt (C0 + 438) [P, Q],
    doc := "of a sequence of scalars and an element of a normed algebra over a normed field: the sum of the series `∑ c n • x ^ n`, `0` outside the radius of convergence (Mathlib `FormalMultilinearSeries.ofScalarsSum`, in a normed algebra)" },
  { name := phrase!"gram matrix entry of $v$ at $v$ and $v$", ty := PQ ⟶ P ⟶ P ⟶ .real, value := .constAt (C0 + 446) [P, Q],
    doc := "of a family of vectors of a real inner product space and two indices: the entry of the Gram matrix of the family, the inner product of the two vectors (Mathlib `Matrix.gram ℝ`, by its entries)" },
  { name := phrase!"xor translation by $v$", ty := P ⟶ (P ⟶ P), value := .constAt (C0 + 447) [P],
    doc := "of an element of a lawful xor set: the map `b ↦ a ^^^ b`, a permutation that is its own inverse (Mathlib `Equiv.xor`, as a map)" },
  { name := phrase!"localization inverse of $v$ in $v$", ty := Q ⟶ SP ⟶ P, value := close <| lamT (Q) (fun _ => tt) fun x => lamT (SP) (fun _ => tt) fun _s => app (lift (.constAt (C0 + 330) [Q, P])) x,
    doc := "of an element `x` of a commutative ring and a commutative algebra over it that is its localization away from `x`, named as the whole set of its elements: the inverse `1 / x` in the algebra; `0` where the algebra is not that localization (Mathlib `IsLocalization.Away.invSelf`, with the class that it takes)" },
  { name := phrase!"localization power of $v$ in $v$ with exponent $v$", ty := Q ⟶ SP ⟶ .real ⟶ P, value := close <| lamT (Q) (fun _ => tt) fun x => lamT (SP) (fun _ => tt) fun _s => lamT (.real) (fun _ => tt) fun m => app2 (lift (.constAt (C0 + 331) [Q, P])) x m,
    doc := "of an element `x` of a commutative ring, a commutative algebra over it that is its localization away from `x`, named as the whole set of its elements, and an integer `m`: `x ^ m` in the algebra; `0` where the algebra is not that localization (Mathlib `selfZPow x B m`, with the class that it takes)" },
  { name := phrase!"unit-padded placement at $v$ of $v$ along $v$", ty := P ⟶ Q ⟶ P ⟶ Q, value := .constAt (C0 + 263) [P, Q],
    doc := "of an index `i`, an element `x` of a type with `1` and an index `j`: `x` where `j = i` and `1` elsewhere, the member at `j` of the family with `x` at `i` (Mathlib `Pi.mulSingle`, for a family of one type); read where the article reads a map or a family from the indices into the type" },
  { name := phrase!"product relation of $v$ and $v$", ty := SP ⟶ SQ ⟶ (P ⟶ Q ⟶ .prop), value := .constAt (C0 + 416) [P, Q],
    doc := "of a subset of one set and a subset of another: the pairs of an element of the first and an element of the second, as a relation (Mathlib `Set.prod`, `s ×ˢ t`); read where the article reads a map or a relation between the two sets" },
  { name := phrase!"product relation of $v$ and $v$", ty := SP ⟶ SP ⟶ RP, value := .constAt (C0 + 416) [P, P],
    doc := "of two subsets of a set: the pairs of an element of the first and an element of the second, as a relation on the set (Mathlib `Set.prod`, `s ×ˢ t`)" },
  { name := phrase!"common point of $v$ and $v$", ty := P ⟶ P ⟶ Q, value := .constAt (C0 + 367) [P, Q],
    doc := "of two lines of an incidence line set with intersection points: the chosen common point of the two where they are different, an arbitrary point where they are equal (Mathlib `Configuration.HasPoints.mkPoint`)" },
  { name := phrase!"line polynomial through $v$ and $v$ of slope $v$", ty := P ⟶ P ⟶ P ⟶ POL, value := .constAt (C0 + 382) [P],
    doc := "of three elements `x`, `y`, `ℓ` of a commutative ring: the polynomial `ℓ (X - x) + y` of the line through `(x, y)` with slope `ℓ` (Mathlib `WeierstrassCurve.Affine.linePolynomial`)" },
  { name := phrase!"lie-regular locus of $v$", ty := SP ⟶ SQ, value := close <| lamT SP (fun _ => tt) fun _ => lift (.constAt (C0 + 426) [P, Q, .par 2]),
    doc := "`Lie-regular locus`, of a module `M` over a commutative ring `R` that is a Lie ring module over a Lie algebra `L` over `R`, both finite and free over `R` and the bracket linear: the set of the elements `x` of `L` that are regular on `M`, that is the coefficient of index the rank of the characteristic polynomial of `⁅x, ·⁆` on `M` is not `0`; empty where one of these hypotheses fails (Mathlib `LieModule.IsRegular R M x`, as the set of such `x`)" },
  { name := phrase!"lie module rank of $v$", ty := SP ⟶ .real, value := close <| lamT SP (fun _ => tt) fun _ => lift (.constAt (C0 + 425) [P, Q, .par 2]),
    doc := "`Lie module rank`, of a module over a commutative ring `R` that is a Lie ring module over a Lie algebra `L` over `R`, both finite and free over `R` and the bracket linear: the least `n` for which the `n`-th coefficient of the characteristic polynomial of `⁅x, ·⁆` is not zero as a polynomial in `x`; `0` where one of these hypotheses fails (Mathlib `LieModule.rank R L M`)" },
  { name := phrase!"orbit polynomial of $v$", ty := P ⟶ POL, value := .constAt (C0 + 364) [P, Q],
    doc := "of an element of a commutative ring acted on by a finite group: the product of `X - y` over the points `y` of its orbit (Mathlib `prodXSubSMul`)" },
  { name := phrase!"point count of $v$", ty := P ⟶ .real, value := .constAt (C0 + 365) [P, Q],
    doc := "of a line of an incidence line set: the number of points on it, `0` where they are infinitely many (Mathlib `Configuration.pointCount`)" },
  { name := phrase!"line count of $v$ in $v$", ty := Q ⟶ SP ⟶ .real, value := .constAt (C0 + 366) [P, Q],
    doc := "of a point and the set of lines of an incidence line set: the number of lines through the point, `0` where they are infinitely many (Mathlib `Configuration.lineCount`)" },
  { name := phrase!"joining line of $v$ and $v$", ty := Q ⟶ Q ⟶ P, value := .constAt (C0 + 368) [P, Q],
    doc := "of two points of an incidence line set with joining lines: the chosen line through the two where they are different, an arbitrary line where they are equal (Mathlib `Configuration.HasLines.mkLine`; in a projective plane this is `Configuration.ProjectivePlane.mkLine`)" },
  { name := phrase!"two-sided inverse of $v$", ty := P ⟶ P, value := .constAt (C0 + 376) [P],
    doc := "of an element of a monoid: the element `b` with `b a = 1` and `a b = 1` where one exists, `1` where none does (Mathlib `Invertible.invOf`, `⅟a`; Mathlib has it for an element with the structure `Invertible a`, which is unique)" },
  { name := phrase!"chosen root of $v$", ty := POL ⟶ P, value := .constAt (C0 + 381) [P],
    doc := "of a polynomial over a commutative ring: a root of it, chosen, where it splits into linear factors and is not constant; `0` otherwise (Mathlib `Polynomial.rootOfSplits`)" },
  { name := phrase!"balancing of $v$ at $v$", ty := PQ ⟶ P ⟶ Q, value := .constAt (C0 + 383) [P, Q],
    doc := "of a map from a finite set to a field of characteristic zero and a point: the value of the map minus the average of its values (Mathlib `Fintype.balance`; Mathlib has it into any additive group with division by natural numbers)" },
  { name := phrase!"ordered product of the first $v$ terms of $v$", ty := .real ⟶ SEQ ⟶ P, value := .constAt (C0 + 384) [P],
    doc := "of a natural number `n` and a sequence in a monoid that need not be commutative: `a_0 a_1 ⋯ a_{n-1}`, in this order (Mathlib `Fin.partialProd`, the last entry for the first `n` terms; its entry `k` is this for `k` terms)" },
  { name := phrase!"ordered sum of the first $v$ terms of $v$", ty := .real ⟶ SEQ ⟶ P, value := .constAt (C0 + 385) [P],
    doc := "of a natural number `n` and a sequence in a monoid that need not be commutative: `a_0 + a_1 + ⋯ + a_{n-1}`, in this order (Mathlib `Fin.partialSum`, the last entry for the first `n` terms; its entry `k` is this for `k` terms)" },
  { name := phrase!"taylor coefficient of $v$ of order $v$ within $v$ at $v$", ty := SEQ ⟶ .real ⟶ (.real ⟶ .prop) ⟶ .real ⟶ P, value := .constAt (C0 + 388) [P],
    doc := "of a function of a real variable into a real normed space, a natural number `k`, a set of real numbers and a point: `1/k!` times the `k`-th iterated derivative of the function within the set at the point (Mathlib `taylorCoeffWithin`)" },
  { name := phrase!"fourier coefficient of $v$ of index $v$ between $v$ and $v$", ty := SEQ ⟶ .real ⟶ .real ⟶ .real ⟶ P, value := .constAt (C0 + 392) [P],
    doc := "of a function of a real variable into a complex normed space, an integer `n` and real numbers `a < b`: the `n`-th Fourier coefficient of the function on the interval from `a` to `b`, taken with the period `b - a`; `0` unless `a < b` (Mathlib `fourierCoeffOn`)" },
  { name := phrase!"signed-sum span of $v$", ty := SP ⟶ SP, value := .constAt (C0 + 396) [P],
    doc := "of a subset of a finite abelian group: the sums `∑ ε_a a` over its elements with signs `ε_a` in `-1, 0, 1` (Mathlib `Finset.addSpan`)" },
  { name := phrase!"signed-product span of $v$", ty := SP ⟶ SP, value := .constAt (C0 + 397) [P],
    doc := "of a subset of a finite abelian group: the products `∏ a ^ ε_a` over its elements with exponents `ε_a` in `-1, 0, 1` (Mathlib `Finset.mulSpan`)" },
  { name := phrase!"system of all subsets of size $v$ in $v$", ty := .real ⟶ SP ⟶ (SP ⟶ .prop), value := .constAt (C0 + 406) [P],
    doc := "of a natural number `n` and a set of the article, named as the whole set: its finite subsets with `n` elements (Mathlib `Set.powersetCard α n`)" },
  { name := phrase!"graph of the adjacency matrix $v$", ty := MAT ⟶ cls 181 Q, value := .constAt (C0 + 407) [P, Q],
    doc := "of a square matrix over a nontrivial ring: the simple graph on its index set in which `i` and `j` are adjacent where the entry is `1`, for a symmetric matrix with entries `0` and `1` and zero diagonal; the graph without edges for another matrix (Mathlib `Matrix.IsAdjMatrix.toGraph`)" },
  { name := phrase!"image graph of $v$ along $v$", ty := GR ⟶ PQ ⟶ cls 181 Q, value := .constAt (C0 + 408) [P, Q],
    doc := "of a simple graph and a map of its vertices to another set: the graph in which two different images of adjacent vertices are adjacent (Mathlib `SimpleGraph.map`)" },
  { name := phrase!"row product of $v$ by $v$ at $v$", ty := (Q ⟶ P) ⟶ MAT ⟶ Q ⟶ P, value := .constAt (C0 + 415) [P, Q],
    doc := "of a vector indexed by a finite index set, a square matrix and an index `j`: the entry `∑ i, v i * A i j` of the product of the row vector with the matrix (Mathlib `Matrix.vecMul`, `v ᵥ* A`)" },
  { name := phrase!"scalar antidiagonal relation of $v$ and $v$ at $v$", ty := SQ ⟶ SP ⟶ P ⟶ (Q ⟶ P ⟶ .prop), value := .constAt (C0 + 417) [P, Q],
    doc := "of a subset `S` of what acts, a subset `T` of the set acted on and a point `a` of it: the pairs of `g` in `S` and `x` in `T` with `g • x = a`, as a relation (Mathlib `Set.smulAntidiagonal`)" },
  { name := phrase!"translation antidiagonal relation of $v$ and $v$ at $v$", ty := SQ ⟶ SP ⟶ P ⟶ (Q ⟶ P ⟶ .prop), value := .constAt (C0 + 418) [P, Q],
    doc := "of a subset `S` of what acts, a subset `T` of the set acted on and a point `a` of it: the pairs of `g` in `S` and `x` in `T` with `g +ᵥ x = a`, as a relation (Mathlib `Set.vaddAntidiagonal`)" },
  { name := phrase!"birkhoff average of $v$ along $v$ of length $v$ at $v$", ty := PQ ⟶ (P ⟶ P) ⟶ .real ⟶ P ⟶ Q, value := close <| lamT PQ (fun _ => tt) fun g => lamT (P ⟶ P) (fun _ => tt) fun f => lamT .real (fun _ => tt) fun n => lamT P (fun _ => tt) fun x => app (app (kk2 (C0 + 419) f g) n) x,
    doc := "of an observable `g` into a real vector space, a map `f` of a type to itself, a natural number `n` and a point: the Birkhoff sum divided by `n`, `(g x + g (f x) + … + g (f^(n-1) x)) / n` (Mathlib `birkhoffAverage ℝ`; Mathlib has it over any division semiring of scalars, three types)" },
  { name := phrase!"commutator map of $v$ at $v$", ty := (P ⟶ P) ⟶ P ⟶ P, value := .constAt (C0 + 304) [P],
    doc := "of a map `φ` of a group to itself and an element `g`: `g / φ g`, the commutator `[g, h]` where `φ` is the conjugation by `h` (Mathlib `MonoidHom.commutatorMap`)" },
  { name := phrase!"generator rank of $v$", ty := SP ⟶ .real, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 307),
    doc := "of a group: the least number of elements that generate it, `0` where it is not finitely generated (Mathlib `Group.rank`, with the instance `Group.FG` that it takes)" },
  { name := phrase!"additive generator rank of $v$", ty := SP ⟶ .real, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 308),
    doc := "of an additive group: the least number of elements that generate it, `0` where it is not finitely generated (Mathlib `AddGroup.rank`, with the instance `AddGroup.FG` that it takes)" },
  { name := phrase!"parabolic eigenvalue of $v$", ty := MAT ⟶ P, value := .constAt (C0 + 312) [P, Q],
    doc := "of a `2 × 2` matrix over a field: half its trace, the only eigenvalue of a parabolic matrix; `0` for a matrix of another size (Mathlib `Matrix.parabolicEigenvalue`)" },
  { name := phrase!"permutation matrix of $v$ over $v$", ty := (Q ⟶ Q) ⟶ SP ⟶ MAT, value := close <| lamT (Q ⟶ Q) (fun _ => tt) fun f => lamT SP (fun _ => tt) fun _ => app (lift (.constAt (C0 + 313) [P, Q])) f,
    doc := "of a bijective map `σ` of a finite index set to itself and a ring: the square matrix with the entry `1` at `(i, σ i)` and `0` elsewhere (Mathlib `Equiv.Perm.permMatrix R σ`, of the permutation that the bijective map is; the identity matrix for a map that is not bijective)" },
  { name := phrase!"preimage relation of $v$ under $v$", ty := (Q ⟶ Q ⟶ .prop) ⟶ PQ ⟶ RP, value := .constAt (C0 + 316) [P, Q],
    doc := "of a relation on a set and a map into the set: `x` is related to `y` when `f x` is related to `f y` (Mathlib `Order.Preimage`, `f ⁻¹ʼo s`)" },
  { name := phrase!"argmax of $v$", ty := PQ ⟶ P, value := .constAt (C0 + 318) [P, Q],
    doc := "of a map from a nonempty set to a conversely well-founded ordered set: a point at which no value is greater (Mathlib `Function.argmax`)" },
  { name := phrase!"hollow box of $v$ at radius $v$", ty := SP ⟶ .real ⟶ SP, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 319),
    doc := "of a locally finite ordered ring and a natural number `n`: the elements of `[-n, n]` that are not in `[-(n-1), n-1]`, a finite set (Mathlib `Finset.box`)" },
  { name := phrase!"sigma-finite carrier of $v$ under $v$", ty := PQ ⟶ cls (K0 + 19) ⟶ SP, value := .constAt (C0 + 320) [P, Q],
    doc := "of a map into a Hausdorff space with a `0` and a measure: a measurable set on which the measure is sigma-finite and outside of which the map is `0` almost everywhere, chosen; the empty set where the map is not almost everywhere finitely strongly measurable (Mathlib `MeasureTheory.AEFinStronglyMeasurable.sigmaFiniteSet`, with the hypothesis that it takes as a proof)" },
  { name := phrase!"bernoulli polynomial of index $v$ over $v$", ty := .real ⟶ SP ⟶ POL, value := close <| lamT .real (fun _ => tt) fun n => lamT SP (fun _ => tt) fun _ => k1 (C0 + 322) n,
    doc := "over a field of characteristic zero, for a natural number `n`: `∑ binom(n, i) B_i X^(n - i)` with the Bernoulli numbers `B_i` (Mathlib `Polynomial.bernoulli n`, a polynomial over the rational numbers, mapped to the field)" },
  { name := phrase!"dedekind zeta value of $v$ at $v$", ty := SP ⟶ .real ⟶ .real, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 323),
    doc := "of a number field and a real number `s`: the value at `s` of its Dedekind zeta function `∑ N(I)^(-s)` over the nonzero integral ideals, a real number for `s > 1` (Mathlib `NumberField.dedekindZeta K s`, its real part at the real number; the function of a complex argument is not said)" },
  { name := phrase!"gauss norm of $v$ under $v$ at radius $v$", ty := POL ⟶ (P ⟶ .real) ⟶ .real ⟶ .real, value := .constAt (C0 + 332) [P],
    doc := "of a polynomial over a ring, a real function `v` on the ring (an absolute value) and a real number `c`: the greatest of the numbers `v (a_i) c^i` over the nonzero coefficients, `0` for the zero polynomial (Mathlib `Polynomial.gaussNorm v c p`)" },
  { name := phrase!"separable contraction degree of $v$ for exponent $v$", ty := POL ⟶ .real ⟶ .real, value := .constAt (C0 + 334) [P],
    doc := "of a polynomial over a commutative ring and a natural number `q`: the degree of a separable contraction of it, its separable degree; `0` where it has none (Mathlib `Polynomial.HasSeparableContraction.degree`, with the hypothesis that it takes as a proof)" },
  { name := phrase!"radical cofactor of $v$", ty := P ⟶ P, value := .constAt (C0 + 335) [P],
    doc := "of an element of a normalized euclidean domain: the element divided by its radical, the product of its normalized prime factors (Mathlib `EuclideanDomain.divRadical`)" },
  { name := phrase!"moebius value of $v$", ty := P ⟶ .real, value := .constAt (C0 + 336) [P],
    doc := "`Möbius value`, of an element of a commutative ring with unique factorization: `(-1)^k` for a squarefree element with `k` prime factors, `0` otherwise (Mathlib `UniqueFactorizationMonoid.moebius`)" },
  { name := phrase!"convolution sum of $v$ and $v$ at $v$", ty := PQ ⟶ PQ ⟶ P ⟶ Q, value := .constAt (C0 + 337) [P, Q],
    doc := "of two maps from a monoid to a ring with a topology and an element `x`: the unconditional sum of `f a * g b` over the pairs with `a * b = x`, `0` where it does not converge (Mathlib `DiscreteConvolution.ringConvolution`)" },
  { name := phrase!"additive convolution sum of $v$ and $v$ at $v$", ty := PQ ⟶ PQ ⟶ P ⟶ Q, value := .constAt (C0 + 338) [P, Q],
    doc := "of two maps from an additive monoid to a ring with a topology and an element `x`: the unconditional sum of `f a * g b` over the pairs with `a + b = x`, `0` where it does not converge (Mathlib `DiscreteConvolution.addRingConvolution`)" },
  { name := phrase!"multiplication fibre relation of $v$", ty := P ⟶ RP, value := .constAt (C0 + 339) [P],
    doc := "of an element `x` of a monoid: the relation of `a` and `b` with `a * b = x`, the set of these pairs (Mathlib `DiscreteConvolution.mulFiber`)" },
  { name := phrase!"addition fibre relation of $v$", ty := P ⟶ RP, value := .constAt (C0 + 340) [P],
    doc := "of an element `x` of an additive monoid: the relation of `a` and `b` with `a + b = x`, the set of these pairs (Mathlib `DiscreteConvolution.addFiber`)" },
  { name := phrase!"dense-range sequence of $v$ at $v$", ty := SP ⟶ .real ⟶ P, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 341),
    doc := "of a nonempty separable topological space and a natural number `n`: the `n`-th term of a chosen sequence with dense range (Mathlib `TopologicalSpace.denseSeq`)" },
  { name := phrase!"compact-exhaustion member of $v$ at $v$", ty := SP ⟶ .real ⟶ SP, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 347),
    doc := "of a sigma-compact topological space and a natural number `n`: the `n`-th set of a chosen increasing sequence of compact sets that cover the space (Mathlib `compactCovering`)" },
  { name := phrase!"homotopy unit of $v$", ty := SP ⟶ P, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 355),
    doc := "of an H-space: its chosen point `e`, neutral for the multiplication up to homotopy (Mathlib `HSpace.e`)" },
  { name := phrase!"extended fixed point of the contraction $v$ near $v$", ty := (P ⟶ P) ⟶ P ⟶ P, value := .constAt (C0 + 356) [P],
    doc := "of a contracting map of a complete extended metric space to itself and a point `x` at finite distance from its image: the fixed point of the map at finite distance from `x`; `x` where the space is not complete, the map not contracting or the distance infinite (Mathlib `ContractingWith.efixedPoint`, with the hypotheses that it takes as proofs)" },
  { name := phrase!"extended fixed point of the contraction $v$ on $v$ near $v$", ty := (P ⟶ P) ⟶ SP ⟶ P ⟶ P, value := .constAt (C0 + 357) [P],
    doc := "of a map of an extended metric space to itself that maps a complete subset into itself and contracts on it, the subset and a point `x` of it at finite distance from its image: the fixed point in the subset at finite distance from `x`; `x` where a hypothesis fails (Mathlib `ContractingWith.efixedPoint'`, with the hypotheses that it takes as proofs)" },
  { name := phrase!"generic-point representative of $v$", ty := SP ⟶ P, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 358),
    doc := "of a quasi-sober irreducible topological space: a chosen point whose closure is the space (Mathlib `genericPoint`)" },
  { name := phrase!"generic-point choice in $v$", ty := SP ⟶ P, value := .constAt (C0 + 359) [P],
    doc := "of an irreducible subset of a quasi-sober topological space: a chosen point whose closure is the closure of the subset; an arbitrary point for a subset that is not irreducible (Mathlib `IsIrreducible.genericPoint`, with the hypothesis that it takes as a proof)" },
  { name := phrase!"lie rank of $v$", ty := SP ⟶ .real, value := close <| lamT SP (fun _ => tt) fun _ => kk (C0 + 360),
    doc := "`Lie rank`, of a Lie algebra that is finite and free as a module over its commutative ring of scalars: the least `n` for which the `n`-th coefficient of the characteristic polynomial of `ad x` is not zero as a polynomial in `x`; `0` where the module is not finite and free (Mathlib `LieAlgebra.rank R L`)" },
  { name := phrase!"rclike square root of $v$", ty := P ⟶ P, value := .constAt (C0 + 362) [P],
    doc := "`RCLike square root`, of an element of the real or the complex numbers as an rclike field: its principal square root, the complex square root where the field is the complex numbers and the real one of the real part where it is the real numbers (Mathlib `RCLike.sqrt`)" },
  { name := phrase!"hitting time of $v$ in $v$ between $v$ and $v$ at $v$", ty := (P ⟶ (Q ⟶ .par 2)) ⟶ (.par 2 ⟶ .prop) ⟶ P ⟶ P ⟶ Q ⟶ P, value := .constAt (C0 + 253) [P, Q, .par 2],
    doc := "of a family of maps indexed by a conditionally complete linear order (a process), a subset of the target, two indices `n`, `m` and a point `w`: the least index `j` in `[n, m]` with `f_j(w)` in the subset, and `m` where there is none (Mathlib `MeasureTheory.hittingBtwn`)" },
  { name := phrase!"trace-form discriminant of $v$", ty := PQ ⟶ .par 2, value := .constAt (C0 + 259) [P, Q, .par 2],
    doc := "of a finite family of elements of a commutative algebra over a commutative ring: the determinant of the matrix of the traces of the products `b_i b_j`, an element of the ring (Mathlib `Algebra.discr`)" },
  { name := phrase!"trace-form entry of $v$ at $v$ and $v$", ty := PQ ⟶ P ⟶ P ⟶ .par 2, value := .constAt (C0 + 260) [P, Q, .par 2],
    doc := "of a family of elements of a commutative algebra over a commutative ring and two indices: the trace of the product `b_i b_j`, the entry of the trace matrix (Mathlib `Algebra.traceMatrix`, entry by entry)" },
  { name := phrase!"fibrewise sum along $v$ of $v$ at $v$", ty := PQ ⟶ (P ⟶ .par 2) ⟶ Q ⟶ .par 2, value := .constAt (C0 + 264) [P, Q, .par 2],
    doc := "of a finite-to-one map `f`, a map `v` from its domain into an additive commutative monoid and a point `b` of its target: the sum of `v(x)` over the `x` with `f(x) = b` (Mathlib `Filter.TendstoCofinite.mapDomain`, with the hypothesis that it takes as an instance; `0` where the map is not finite-to-one)" },
  { name := phrase!"translation-shifted value of $v$ by $v$ at $v$", ty := PQ ⟶ P ⟶ P ⟶ Q, value := .constAt (C0 + 265) [P, Q],
    doc := "of a map `x` from an additive monoid (a configuration), an element `g` and an element `h`: the value at `h` of the configuration shifted by `g` (Mathlib `SymbolicDynamics.FullShift.shift`, value by value)" },
  { name := phrase!"product-shifted value of $v$ by $v$ at $v$", ty := PQ ⟶ P ⟶ P ⟶ Q, value := .constAt (C0 + 266) [P, Q],
    doc := "of a map `x` from a monoid (a configuration), an element `g` and an element `h`: the value at `h` of the configuration shifted by `g` (Mathlib `SymbolicDynamics.FullShift.mulShift`, value by value)" },
  { name := phrase!"accumulation of $v$ up to $v$", ty := (P ⟶ SQ) ⟶ P ⟶ SQ, value := .constAt (C0 + 270) [P, Q],
    doc := "of a family of subsets indexed by a type with `≤` and an index `i`: the union of the members at the indices `j ≤ i` (Mathlib `Set.accumulate`)" },
  { name := phrase!"dissipation of $v$ up to $v$", ty := (P ⟶ SQ) ⟶ P ⟶ SQ, value := .constAt (C0 + 271) [P, Q],
    doc := "of a family of subsets indexed by a type with `≤` and an index `i`: the intersection of the members at the indices `j ≤ i` (Mathlib `Set.dissipate`)" },
  { name := phrase!"disjointed member of $v$ at $v$", ty := (.real ⟶ SP) ⟶ .real ⟶ SP, value := .constAt (C0 + 280) [P],
    doc := "of a sequence of subsets and a natural number `n`: the member at `n` without the members at the smaller numbers (Mathlib `disjointed`, for a sequence of subsets indexed by the natural numbers; Mathlib has it for a family in a generalized Boolean algebra indexed by a locally finite order with a least element)" },
  { name := phrase!"membership partition of $v$ at stage $v$", ty := (.real ⟶ SP) ⟶ .real ⟶ (SP ⟶ .prop), value := .constAt (C0 + 281) [P],
    doc := "of a sequence of subsets and a natural number `n`: the partition of the type by membership in the members at `0, …, n - 1` (Mathlib `memPartition`)" },
  { name := phrase!"membership cell of $v$ at stage $v$ around $v$", ty := (.real ⟶ SP) ⟶ .real ⟶ P ⟶ SP, value := .constAt (C0 + 282) [P],
    doc := "of a sequence of subsets, a natural number `n` and a point: the set of the membership partition at stage `n` that contains the point (Mathlib `memPartitionSet`)" },
  { name := phrase!"earliest-difference index of $v$ and $v$", ty := (.real ⟶ P) ⟶ (.real ⟶ P) ⟶ .real, value := .constAt (C0 + 283) [P],
    doc := "of two sequences in a type: the least natural number at which their terms differ, `0` where the sequences agree at the natural numbers (Mathlib `PiNat.firstDiff`, for sequences in one type)" },
  { name := phrase!"arithmetic-geometric sequence of $v$ and $v$ from $v$ at $v$", ty := P ⟶ P ⟶ P ⟶ .real ⟶ P, value := .constAt (C0 + 285) [P],
    doc := "of three elements `a`, `b`, `u` of a type with `*` and `+` and a natural number `n`: the term at `n` of the sequence with `u_0 = u` and `u_{k+1} = a u_k + b` (Mathlib `arithGeom`)" },
  { name := phrase!"natural parameterization of $v$ on $v$ from $v$ at $v$", ty := PQ ⟶ SP ⟶ P ⟶ .real ⟶ Q, value := .constAt (C0 + 288) [P, Q],
    doc := "of a map from a linear order into an extended pseudometric space, a set, a base point `a` and a real number `t`: the value of the map at a point of the set whose signed variation from `a` is `t`, the reparameterization by arc length (Mathlib `naturalParameterization`)" },
  { name := phrase!"limit-extension value of $v$ from $v$ at $v$", ty := PQ ⟶ SP ⟶ P ⟶ Q, value := .constAt (C0 + 289) [P, Q],
    doc := "of a map between topological spaces, a subset and a point `x`: a limit of the map at `x` along the subset where there is one, and an arbitrary value otherwise (Mathlib `extendFrom A f x`)" },
  { name := phrase!"countable-basis system of $v$", ty := SP ⟶ (SP ⟶ .prop), value := .constAt (C0 + 294) [P],
    doc := "of a second-countable topological space: a chosen countable basis of its topology (Mathlib `TopologicalSpace.countableBasis`)" },
  { name := phrase!"countable-generator system of $v$", ty := SP ⟶ (SP ⟶ .prop), value := .constAt (C0 + 295) [P],
    doc := "of a countably generated measurable space: a chosen countable set of subsets that generates its sigma-algebra and contains the empty set (Mathlib `MeasurableSpace.countableGeneratingSet`)" },
  { name := phrase!"countable-generator member of $v$ at stage $v$", ty := SP ⟶ .real ⟶ SP, value := .constAt (C0 + 296) [P],
    doc := "of a countably generated measurable space and a natural number `n`: the `n`-th set of a chosen sequence of sets that generates its sigma-algebra (Mathlib `MeasurableSpace.natGeneratingSequence`)" },
  { name := phrase!"countable-generator partition of $v$ at stage $v$", ty := SP ⟶ .real ⟶ (SP ⟶ .prop), value := .constAt (C0 + 297) [P],
    doc := "of a countably generated measurable space and a natural number `n`: the partition by membership in the first `n` sets of the chosen generating sequence, a finite partition into measurable sets (Mathlib `MeasurableSpace.countablePartition`)" },
  { name := phrase!"countable-generator cell of $v$ at stage $v$", ty := P ⟶ .real ⟶ SP, value := .constAt (C0 + 298) [P],
    doc := "of a point of a countably generated measurable space and a natural number `n`: the set of the countable partition at stage `n` that contains the point (Mathlib `MeasurableSpace.countablePartitionSet`)" },
  { name := phrase!"countable-generator atom of $v$ along $v$", ty := SP ⟶ (.real ⟶ .prop) ⟶ SP, value := .constAt (C0 + 299) [P],
    doc := "of a countably generated measurable space and a set of numbers: the intersection over the natural numbers `n` of the `n`-th set of the chosen generating sequence where `n` is in the set, and of its complement where it is not (Mathlib `MeasurableSpace.countablyGeneratedAtom`, with the set of natural numbers as the predicate)" },
  { name := phrase!"upper-topology basis system of $v$", ty := SP ⟶ (SP ⟶ .prop), value := .constAt (C0 + 300) [P],
    doc := "of a preordered set: the complements of the lower closures of the finite sets, a basis of the upper topology (Mathlib `Topology.IsUpper.upperBasis`)" },
  { name := phrase!"lower-topology basis system of $v$", ty := SP ⟶ (SP ⟶ .prop), value := .constAt (C0 + 301) [P],
    doc := "of a preordered set: the complements of the upper closures of the finite sets, a basis of the lower topology (Mathlib `Topology.IsLower.lowerBasis`)" },
  { name := phrase!"lawson-topology basis system of $v$", ty := SP ⟶ (SP ⟶ .prop), value := .constAt (C0 + 302) [P],
    doc := "of a preordered set: the Scott-open sets without the upper closure of a finite set, a basis of the Lawson topology (Mathlib `Topology.IsLawson.lawsonBasis`)" },
  { name := phrase!"left action of $v$ on $v$", ty := Q ⟶ P ⟶ P, value := .constAt (C0 + 230) [P, Q],
    doc := "of an object `c` of a monoidal category and an object `d` of a category it acts on from the left: the object `c ⊙ₗ d` (Mathlib `CategoryTheory.MonoidalCategory.MonoidalLeftActionStruct.actionObj`)" },
  { name := phrase!"right action of $v$ on $v$", ty := Q ⟶ P ⟶ P, value := .constAt (C0 + 231) [P, Q],
    doc := "of an object `c` of a monoidal category and an object `d` of a category it acts on from the right: the object `d ⊙ᵣ c` (Mathlib `CategoryTheory.MonoidalCategory.MonoidalRightActionStruct.actionObj`)" },
  { name := phrase!"hom-object of $v$ into $v$", ty := P ⟶ P ⟶ Q, value := .constAt (C0 + 234) [P, Q],
    doc := "of two objects of a category enriched over a monoidal category `V`: the object `X ⟶[V] Y` of `V` of the morphisms (Mathlib `CategoryTheory.EnrichedCategory.Hom`)" },
  { name := phrase!"right dual of $v$", ty := P ⟶ P, value := .constAt (C0 + 235) [P],
    doc := "of an object of a right rigid monoidal category: its chosen right dual (Mathlib `CategoryTheory.HasRightDual.rightDual`)" },
  { name := phrase!"left dual of $v$", ty := P ⟶ P, value := .constAt (C0 + 236) [P],
    doc := "of an object of a left rigid monoidal category: its chosen left dual (Mathlib `CategoryTheory.HasLeftDual.leftDual`)" },
  { name := phrase!"chosen fibrant resolution of $v$", ty := P ⟶ P, value := .constAt (C0 + 242) [P],
    doc := "of an object `X` of a model category: a fibrant object `X'` with a trivial cofibration `X ⟶ X'` (Mathlib `HomotopicalAlgebra.FibrantObject.HoCat.resolutionObj`)" },
  { name := phrase!"chosen cofibrant resolution of $v$", ty := P ⟶ P, value := .constAt (C0 + 243) [P],
    doc := "of an object `X` of a model category: a cofibrant object `X'` with a trivial fibration `X' ⟶ X` (Mathlib `HomotopicalAlgebra.CofibrantObject.HoCat.resolutionObj`)" },
  { name := phrase!"relation-minimal element of $v$ under $v$", ty := SP ⟶ RP ⟶ P, value := close <| lamT SP (fun _ => tt) fun s => lamT RP (fun _ => tt) fun r => k2 (C0 + 156) r s,
    doc := "of a nonempty subset and a well-founded relation: an element of the subset to which no element of it is related (Mathlib `WellFounded.min`, with the hypothesis that it takes as a proof; an arbitrary element where the hypothesis fails)" },
  { name := phrase!"well-founded strict bound of $v$ under $v$", ty := SP ⟶ RP ⟶ P, value := close <| lamT SP (fun _ => tt) fun s => lamT RP (fun _ => tt) fun r => k2 (C0 + 157) r s,
    doc := "of a subset bounded under a well-founded relation: a minimal element among those to which every element of the subset is related (Mathlib `WellFounded.sup`, with the hypothesis that it takes as a proof; an arbitrary element where the hypothesis fails)" },
  { name := phrase!"well-ordered minimum of $v$", ty := SP ⟶ P, value := .constAt (C0 + 158) [P],
    doc := "of a nonempty subset of a set on which `<` is well-founded: a minimal element of it (Mathlib `WellFoundedLT.min`, with the hypothesis that it takes as a proof; an arbitrary element where the hypothesis fails)" },
  { name := phrase!"well-founded maximum of $v$", ty := SP ⟶ P, value := .constAt (C0 + 159) [P],
    doc := "of a nonempty subset of a set on which `>` is well-founded: a maximal element of it (Mathlib `WellFoundedGT.max`, with the hypothesis that it takes as a proof; an arbitrary element where the hypothesis fails)" },
  { name := phrase!"argmax of $v$ on the nonempty set $v$", ty := PQ ⟶ SP ⟶ P, value := .constAt (C0 + 160) [P, Q],
    doc := "of a map into a set on which `>` is well-founded and a nonempty set: a point of the set at which no value on the set is greater (Mathlib `Function.argmaxOn`, with the hypothesis that it takes as a proof; an arbitrary element where the hypothesis fails)" },
  { name := phrase!"enumeration of the countable set $v$ padded by $v$ at $v$", ty := SP ⟶ P ⟶ .real ⟶ P, value := .constAt (C0 + 161) [P],
    doc := "of a countable subset, an element and a natural number `n`: the `n`-th term of a sequence that lists the subset, with the element where the encoding has none (Mathlib `Set.enumerateCountable`, with the hypothesis that it takes as a proof; the element itself where the subset is not countable)" },
  { name := phrase!"unique member of $v$", ty := SP ⟶ P, value := .constAt (C0 + 162) [P],
    doc := "of a subset of a finite type with exactly one element: that element (Mathlib `Fintype.choose`, with the hypothesis that it takes as a proof; an arbitrary element where the hypothesis fails)" },
  { name := phrase!"average of $v$ over the finite set $v$", ty := (P ⟶ .real) ⟶ SP ⟶ .real, value := .constAt (C0 + 164) [P],
    doc := "of a real function and a finite set: the sum of its values on the set divided by the number of elements, `0` for the empty set (Mathlib `Finset.expect`, `𝔼 i ∈ s, f i`, for real values)" },
  { name := phrase!"difference-set of the finite sets $v$ and $v$", ty := SP ⟶ SP ⟶ SP, value := .constAt (C0 + 165) [P],
    doc := "of two finite sets of elements of a generalized Boolean algebra: the differences `a \\ b` of an element of the first and one of the second (Mathlib `Finset.diffs`, `s \\\\ t`)" },
  { name := phrase!"disjoint-supremum set of the finite sets $v$ and $v$", ty := SP ⟶ SP ⟶ SP, value := .constAt (C0 + 166) [P],
    doc := "of two finite sets of elements of a generalized Boolean algebra: the joins `a ⊔ b` of a disjoint element of the first and one of the second (Mathlib `Finset.disjSups`, `s ○ t`; Mathlib asks for a join-semilattice with a least element only)" },
  { name := phrase!"complement-set of the finite set $v$", ty := SP ⟶ SP, value := .constAt (C0 + 167) [P],
    doc := "of a finite set of elements of a Boolean algebra: the complements of its elements (Mathlib `Finset.compls`, `sᶜˢ`)" },
  { name := phrase!"truncated supremum of $v$ at $v$", ty := SP ⟶ P ⟶ P, value := .constAt (C0 + 168) [P],
    doc := "of a finite set of elements of a bounded lattice and an element: the join of the elements of the set above the element, the greatest element where there is none (Mathlib `Finset.truncatedSup`)" },
  { name := phrase!"truncated infimum of $v$ at $v$", ty := SP ⟶ P ⟶ P, value := .constAt (C0 + 169) [P],
    doc := "of a finite set of elements of a bounded lattice and an element: the meet of the elements of the set below the element, the least element where there is none (Mathlib `Finset.truncatedInf`)" },
  { name := phrase!"uv-compression of $v$ along $v$ and $v$", ty := SP ⟶ P ⟶ P ⟶ SP, value := close <| lamT SP (fun _ => tt) fun s => lamT P (fun _ => tt) fun u => lamT P (fun _ => tt) fun v => app (k2 (C0 + 170) u v) s,
    doc := "of a finite set of elements of a generalized Boolean algebra and two elements `u`, `v`: each element `a` is replaced by `(a ⊔ u) \\ v` where `u` is disjoint from it and `v` below it, unless that is already in the set (Mathlib `UV.compression`)" },
  { name := phrase!"down-compression of $v$ along $v$", ty := (SP ⟶ .prop) ⟶ P ⟶ (SP ⟶ .prop), value := close <| lamT (SP ⟶ .prop) (fun _ => tt) fun c => lamT P (fun _ => tt) fun a => k2 (C0 + 172) a c,
    doc := "of a set of subsets of a finite type and an element: the element is removed from each member, unless the smaller set is already a member (Mathlib `Down.compression`, `𝓓 a 𝒜`)" },
  { name := phrase!"falling system of $v$ at size $v$", ty := (SP ⟶ .prop) ⟶ .real ⟶ (SP ⟶ .prop), value := .constAt (C0 + 173) [P],
    doc := "of a set of subsets of a finite type and a natural number `k`: the sets of `k` elements that are contained in a member (Mathlib `Finset.falling`)" },
  { name := phrase!"colex segment ending at $v$", ty := SP ⟶ (SP ⟶ .prop), value := .constAt (C0 + 175) [P],
    doc := "of a subset of a finite linearly ordered type: the sets with as many elements that are at most it in the colexicographic order (Mathlib `Finset.Colex.initSeg`)" },
  { name := phrase!"vc-dimension of $v$", ty := (SP ⟶ .prop) ⟶ .real, value := .constAt (C0 + 176) [P],
    doc := "of a set of subsets of a finite type: the largest number of elements of a set that it shatters (Mathlib `Finset.vcDim`)" },
  { name := phrase!"ahlswede-zhang sup-sum of $v$", ty := (SP ⟶ .prop) ⟶ .real, value := .constAt (C0 + 177) [P],
    doc := "of a set of subsets of a finite type: the sum over all sets `s` of `|truncatedSup 𝒜 s| / (|s| choose(n, |s|))`, the quantity of the Ahlswede-Zhang identity (Mathlib `AhlswedeZhang.supSum`)" },
  { name := phrase!"ahlswede-zhang inf-sum of $v$", ty := (SP ⟶ .prop) ⟶ .real, value := .constAt (C0 + 178) [P],
    doc := "of a set of subsets of a finite type: the sum over all sets `s` of `|truncatedInf 𝒜 s| / (|s| choose(n, |s|))` (Mathlib `AhlswedeZhang.infSum`)" },
  { name := phrase!"system of proper subsets of the finite set $v$", ty := SP ⟶ (SP ⟶ .prop), value := .constAt (C0 + 179) [P],
    doc := "of a finite subset: its subsets other than itself (Mathlib `Finset.ssubsets`)" },
  { name := phrase!"interedge relation of $v$ between $v$ and $v$", ty := GR ⟶ SP ⟶ SP ⟶ RP, value := .constAt (C0 + 180) [P],
    doc := "of a simple graph and two finite sets of vertices: the pairs of a vertex of the first and an adjacent vertex of the second, as a relation (Mathlib `SimpleGraph.interedges`)" },
  { name := phrase!"irregularity witness of $v$ at $v$ from $v$ to $v$", ty := GR ⟶ .real ⟶ SP ⟶ SP ⟶ SP, value := .constAt (C0 + 182) [P],
    doc := "of a simple graph, a real number `ε` and two finite sets of vertices that are not `ε`-uniform: a subset of the first set that witnesses it, the same for every second set but one; the first set where they are uniform (Mathlib `SimpleGraph.nonuniformWitness`, over the real numbers)" },
  { name := phrase!"bipartite interedge relation of $v$ between $v$ and $v$", ty := (P ⟶ SQ) ⟶ SP ⟶ SQ ⟶ (P ⟶ SQ), value := .constAt (C0 + 183) [P, Q],
    doc := "of a relation between two types and a finite set of each: the related pairs of an element of the first set and one of the second, as a relation (Mathlib `Rel.interedges`)" },
  { name := phrase!"bipartite edge density of $v$ between $v$ and $v$", ty := (P ⟶ SQ) ⟶ SP ⟶ SQ ⟶ .real, value := .constAt (C0 + 184) [P, Q],
    doc := "of a relation between two types and a finite set of each: the number of related pairs of an element of each, divided by the number of all such pairs (Mathlib `Rel.edgeDensity`)" },
  { name := phrase!"bipartite lower fibre of $v$ in $v$ at $v$", ty := (P ⟶ SQ) ⟶ SP ⟶ Q ⟶ SP, value := .constAt (C0 + 185) [P, Q],
    doc := "of a relation between two types, a finite set of the first and an element of the second: the elements of the set that are related to it (Mathlib `Finset.bipartiteBelow`)" },
  { name := phrase!"bipartite upper fibre of $v$ in $v$ at $v$", ty := (P ⟶ SQ) ⟶ SQ ⟶ P ⟶ SQ, value := .constAt (C0 + 186) [P, Q],
    doc := "of a relation between two types, a finite set of the second and an element of the first: the elements of the set to which it is related (Mathlib `Finset.bipartiteAbove`)" },
  { name := phrase!"diagonal relation of the finite set $v$", ty := SP ⟶ RP, value := .constAt (C0 + 187) [P],
    doc := "of a finite subset: the pairs `(a, a)` of an element of it with itself, as a relation (Mathlib `Finset.diag`)" },
  { name := phrase!"centroid of $v$ over the finite set $v$", ty := PQ ⟶ SP ⟶ Q, value := .constAt (C0 + 188) [P, Q],
    doc := "of a family of points of a real normed space and a finite set of indices: the affine combination of the points with equal weights (Mathlib `Finset.centroid ℝ`; Mathlib has it for an affine space over a division ring, three types: here the space is a real normed space as an affine space over itself)" },
  { name := phrase!"lagrange basis polynomial of $v$ over the finite set $v$ at $v$", ty := PQ ⟶ SP ⟶ P ⟶ cls 180 Q, value := .constAt (C0 + 189) [P, Q],
    doc := "of a map into a field, a finite set of indices and an index `i`: the polynomial that is `1` at `v i` and `0` at the `v j` of the other indices of the set, where the map is injective on the set (Mathlib `Lagrange.basis`)" },
  { name := phrase!"nodal weight of $v$ over the finite set $v$ at $v$", ty := PQ ⟶ SP ⟶ P ⟶ Q, value := .constAt (C0 + 190) [P, Q],
    doc := "of a map into a field, a finite set of indices and an index `i`: the product of the `(v i - v j)⁻¹` over the other indices `j` of the set (Mathlib `Lagrange.nodalWeight`)" },
  { name := phrase!"finite antidiagonal relation of $v$", ty := P ⟶ RP, value := .constAt (C0 + 193) [P],
    doc := "of an element `n` of a type with finite antidiagonals: the pairs with sum `n`, as a relation (Mathlib `Finset.antidiagonal`)" },
  { name := phrase!"finite multiplicative antidiagonal relation of $v$", ty := P ⟶ RP, value := .constAt (C0 + 194) [P],
    doc := "of an element `n` of a type with finite antidiagonals: the pairs with product `n`, as a relation (Mathlib `Finset.mulAntidiagonal`)" },
  { name := phrase!"difference quotient of $v$ from $v$ to $v$", ty := PQ ⟶ P ⟶ P ⟶ Q, value := .constAt (C0 + 195) [P, Q],
    doc := "of a map from a field to a vector space over it and two points: `(b - a)⁻¹ • (f b - f a)`, `0` where `b = a` (Mathlib `slope`; Mathlib has it into an affine space over the field, three types: here the vector space is an affine space over itself)" },
  { name := phrase!"affine point span of $v$", ty := SP ⟶ SP, value := .constAt (C0 + 198) [P],
    doc := "of a subset of a real normed space: the points of its affine span: a point of it plus a vector of the span of the differences of its points (Mathlib `spanPoints ℝ`; Mathlib has it for an affine space over a ring or field, three types: here the space is a real normed space as an affine space over itself)" },
  { name := phrase!"asymptotic cone of $v$", ty := SP ⟶ SP, value := .constAt (C0 + 199) [P],
    doc := "of a subset of a real normed space: the directions in which it extends to infinity: the vectors `v` with `x + t v` frequently near it as `t` grows, for a point `x` (Mathlib `asymptoticCone ℝ`; Mathlib has it for an affine space over a ring or field, three types: here the space is a real normed space as an affine space over itself)" },
  { name := phrase!"dense extension of $v$ along $v$ at $v$", ty := (P ⟶ .par 2) ⟶ PQ ⟶ Q ⟶ .par 2, value := .constAt (C0 + 204) [P, Q, .par 2],
    doc := "of a map `f` from a topological space, a map `i` from the same space that induces its topology and has dense range, and a point `y` of the target of `i`: a limit of `f` along the points whose images under `i` tend to `y` (Mathlib `IsDenseInducing.extend`, with the hypothesis that it takes as a proof; an arbitrary element where the hypothesis fails)" },
  { name := phrase!"nilpotency length of $v$", ty := SP ⟶ .real, value := close <| lamT SP (fun _ => tt) fun _ => kk (C0 + 205),
    doc := "of a Lie ring module over a Lie ring: the least `k` for which the `k`-th term of its lower central series is `0`, `0` where there is none (Mathlib `LieModule.nilpotencyLength L M`)" },
  { name := phrase!"quadratic character value of $v$", ty := P ⟶ .real, value := .constAt (C0 + 206) [P],
    doc := "of an element of a monoid with zero: `0` at `0`, `1` at a square other than `0`, `-1` otherwise (Mathlib `quadraticCharFun`)" },
  { name := phrase!"approximate additive order set of $v$ at $v$ within $v$", ty := SP ⟶ .real ⟶ .real ⟶ SP, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 207),
    doc := "of a seminormed additive group, a natural number `n` and a real number `δ`: the points within `δ` of a point of additive order `n` (Mathlib `approxAddOrderOf`)" },
  { name := phrase!"approximate order set of $v$ at $v$ within $v$", ty := SP ⟶ .real ⟶ .real ⟶ SP, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 208),
    doc := "of a multiplicative seminormed group, a natural number `n` and a real number `δ`: the points within `δ` of a point of order `n` (Mathlib `approxOrderOf`)" },
  { name := phrase!"additively well-approximable set of $v$ along $v$", ty := SP ⟶ (.real ⟶ .real) ⟶ SP, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 209),
    doc := "of a seminormed additive group and a sequence `δ` of real numbers: the points that lie in `approxAddOrderOf A n (δ n)` for infinitely many `n > 0` (Mathlib `addWellApproximable`, of the values of the sequence at the natural numbers)" },
  { name := phrase!"well-approximable set of $v$ along $v$", ty := SP ⟶ (.real ⟶ .real) ⟶ SP, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 210),
    doc := "of a multiplicative seminormed group and a sequence `δ` of real numbers: the points that lie in `approxOrderOf A n (δ n)` for infinitely many `n > 0` (Mathlib `wellApproximable`, of the values of the sequence at the natural numbers)" },
  { name := phrase!"dedekind zeta residue of $v$", ty := SP ⟶ .real, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 211),
    doc := "of a number field: the residue at `1` of its Dedekind zeta function, given by the class number formula (Mathlib `NumberField.dedekindZeta_residue`)" },
  { name := phrase!"real-unit index of $v$", ty := SP ⟶ .real, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 212),
    doc := "of a field, meant for a CM field: the index in the units of its ring of integers of the subgroup generated by the real units and the roots of unity, `1` or `2` (Mathlib `NumberField.IsCMField.indexRealUnits`)" },
  { name := phrase!"operator logarithm of $v$", ty := P ⟶ P, value := .constAt (C0 + 213) [P],
    doc := "of an element of a unital C*-algebra: the real logarithm applied to it by the continuous functional calculus, `0` where the element is not selfadjoint (Mathlib `CFC.log`)" },
  { name := phrase!"operator absolute value of $v$", ty := P ⟶ P, value := .constAt (C0 + 214) [P],
    doc := "of an element of a unital C*-algebra: the square root of `a⋆ a` (Mathlib `CFC.abs`, with the spectral order of the algebra)" },
  { name := phrase!"operator power of $v$ to the real exponent $v$", ty := P ⟶ .real ⟶ P, value := .constAt (C0 + 215) [P],
    doc := "of an element of a unital C*-algebra and a real number `y`: the function `x ↦ x ^ y` applied to it by the continuous functional calculus, meant for a nonnegative element (Mathlib `CFC.rpow`, `a ^ y`, with the spectral order of the algebra)" },
  { name := phrase!"lie bracket of the vector fields $v$ and $v$ at $v$", ty := (P ⟶ P) ⟶ (P ⟶ P) ⟶ P ⟶ P, value := .constAt (C0 + 216) [P, Q],
    doc := "of two maps of a normed space over a nontrivially normed field to itself, as vector fields, and a point: `DW(x) (V x) - DV(x) (W x)` (Mathlib `VectorField.lieBracket`)" },
  { name := phrase!"lie bracket of the vector fields $v$ and $v$ within $v$ at $v$", ty := (P ⟶ P) ⟶ (P ⟶ P) ⟶ SP ⟶ P ⟶ P, value := .constAt (C0 + 217) [P, Q],
    doc := "of two vector fields on a normed space, a subset and a point: their Lie bracket with the derivatives within the subset (Mathlib `VectorField.lieBracketWithin`)" },
  { name := phrase!"pullback of the vector field $v$ under $v$ at $v$", ty := (Q ⟶ Q) ⟶ PQ ⟶ P ⟶ P, value := close <| lamT (Q ⟶ Q) (fun _ => tt) fun v => lamT PQ (fun _ => tt) fun f => lamT P (fun _ => tt) fun x => app (app2 (lift (.constAt (C0 + 218) [P, Q, .par 2])) f v) x,
    doc := "of a vector field on the target of a map between normed spaces over a nontrivially normed field and a point: `Df(x)⁻¹ (V (f x))`, `0` where the derivative is not invertible (Mathlib `VectorField.pullback`)" },
  { name := phrase!"pullback of the vector field $v$ under $v$ within $v$ at $v$", ty := (Q ⟶ Q) ⟶ PQ ⟶ SP ⟶ P ⟶ P, value := close <| lamT (Q ⟶ Q) (fun _ => tt) fun v => lamT PQ (fun _ => tt) fun f => lamT SP (fun _ => tt) fun s => lamT P (fun _ => tt) fun x => app (app (app2 (lift (.constAt (C0 + 219) [P, Q, .par 2])) f v) s) x,
    doc := "of a vector field on the target of a map between normed spaces, a subset and a point: the pullback with the derivative within the subset (Mathlib `VectorField.pullbackWithin`)" },
  { name := phrase!"laplacian of $v$ within $v$ at $v$", ty := PQ ⟶ SP ⟶ P ⟶ Q, value := .constAt (C0 + 223) [P, Q],
    doc := "of a map from a finite-dimensional real inner product space to a real normed space, a subset and a point: the sum of the second derivatives within the subset along an orthonormal basis (Mathlib `InnerProductSpace.laplacianWithin`; `0` where the space is not finite-dimensional)" },
  { name := phrase!"gram-schmidt vector of $v$ at $v$", ty := (.real ⟶ P) ⟶ .real ⟶ P, value := .constAt (C0 + 224) [P],
    doc := "of a sequence in a real inner product space and a natural number `n`: `f n` minus its orthogonal projection onto the span of the earlier terms (Mathlib `InnerProductSpace.gramSchmidt ℝ`, for a sequence indexed by the natural numbers; Mathlib has it for a family indexed by a well-ordered type and for real or complex scalars)" },
  { name := phrase!"normalised gram-schmidt vector of $v$ at $v$", ty := (.real ⟶ P) ⟶ .real ⟶ P, value := .constAt (C0 + 225) [P],
    doc := "of a sequence in a real inner product space and a natural number `n`: the Gram-Schmidt vector divided by its norm, `0` where that is `0` (Mathlib `InnerProductSpace.gramSchmidtNormed ℝ`, for a sequence indexed by the natural numbers; Mathlib has it for a family indexed by a well-ordered type and for real or complex scalars)" },
  { name := phrase!"fundamental interior of $v$", ty := SP ⟶ SP, value := .constAt (C0 + 142) [P, Q],
    doc := "of a subset of a set with an action of a group: its points that lie in no translate of it by an element other than `1` (Mathlib `MeasureTheory.fundamentalInterior G s`)" },
  { name := phrase!"fundamental frontier of $v$", ty := SP ⟶ SP, value := .constAt (C0 + 143) [P, Q],
    doc := "of a subset of a set with an action of a group: its points that also lie in a translate of it by an element other than `1` (Mathlib `MeasureTheory.fundamentalFrontier G s`)" },
  { name := phrase!"additive fundamental interior of $v$", ty := SP ⟶ SP, value := .constAt (C0 + 144) [P, Q],
    doc := "of a subset of a set with an additive action of an additive group: its points that lie in no translate of it by an element other than `0` (Mathlib `MeasureTheory.addFundamentalInterior G s`)" },
  { name := phrase!"additive fundamental frontier of $v$", ty := SP ⟶ SP, value := .constAt (C0 + 145) [P, Q],
    doc := "of a subset of a set with an additive action of an additive group: its points that also lie in a translate of it by an element other than `0` (Mathlib `MeasureTheory.addFundamentalFrontier G s`)" },
  { name := phrase!"unit-partition index of scale $v$ of $v$ at $v$", ty := .real ⟶ (P ⟶ .real) ⟶ P ⟶ .real, value := .constAt (C0 + 146) [P],
    doc := "of a natural number `n`, a real vector `x` and an index `i`: the coordinate `⌈n x_i⌉ - 1` of the index of the box of the partition into boxes of side `1/n` that contains `x` (Mathlib `BoxIntegral.unitPartition.index`)" },
  { name := phrase!"unit-partition tag of scale $v$ of $v$ at $v$", ty := .real ⟶ (P ⟶ .real) ⟶ P ⟶ .real, value := .constAt (C0 + 147) [P],
    doc := "of a natural number `n`, an integer vector `ν` and an index `i`: the coordinate `(ν_i + 1)/n` of the tag of the box of index `ν` of the partition into boxes of side `1/n` (Mathlib `BoxIntegral.unitPartition.tag`)" },
  { name := phrase!"egorov set of $v$ to $v$ at precision $v$ from $v$", ty := (P ⟶ (Q ⟶ .par 2)) ⟶ (Q ⟶ .par 2) ⟶ .real ⟶ P ⟶ SQ, value := .constAt (C0 + 148) [P, Q, .par 2],
    doc := "of a family of maps into an extended pseudometric space indexed by a preordered set, a map, a natural number `n` and an index `j`: the points `x` at which some `f_k(x)` with `k ≥ j` is at distance more than `1/(n+1)` from `g(x)` (Mathlib `MeasureTheory.Egorov.notConvergentSeq`)" },
  { name := phrase!"ae-measurable representative of $v$ at $v$", ty := PQ ⟶ P ⟶ Q, value := .constAt (C0 + 149) [P, Q],
    doc := "of a map from a measure space to a measurable space and a point: the value at the point of the chosen measurable map that is equal to it almost everywhere; the value of the map itself where it has no such representative (Mathlib `AEMeasurable.mk`, for the measure `volume`)" },
  { name := phrase!"ae-strongly-measurable representative of $v$ at $v$", ty := PQ ⟶ P ⟶ Q, value := .constAt (C0 + 150) [P, Q],
    doc := "of a map from a measure space to a topological space and a point: the value at the point of the chosen strongly measurable map that is equal to it almost everywhere; the value of the map itself where it has no such representative (Mathlib `MeasureTheory.AEStronglyMeasurable.mk`, for the measure `volume`)" },
  { name := phrase!"ae-finitely-strongly-measurable representative of $v$ at $v$", ty := PQ ⟶ P ⟶ Q, value := .constAt (C0 + 151) [P, Q],
    doc := "of a map from a measure space to a topological space with a zero and a point: the value at the point of the chosen map that is a limit of simple functions with supports of finite measure and is equal to it almost everywhere; the value of the map itself where it has no such representative (Mathlib `MeasureTheory.AEFinStronglyMeasurable.mk`, for the measure `volume`)" },
  { name := phrase!"singular null set of $v$ against $v$", ty := cls (K0 + 19) ⟶ cls (K0 + 19) ⟶ SP, value := .constAt (C0 + 152) [P],
    doc := "of two mutually singular measures: the chosen measurable set of measure zero for the first whose complement has measure zero for the second; the empty set for measures that are not mutually singular (Mathlib `MeasureTheory.Measure.MutuallySingular.nullSet`)" },
  { name := phrase!"ae-measurable representative of $v$ under $v$ at $v$", ty := PQ ⟶ cls (K0 + 19) ⟶ P ⟶ Q, value := .constAt (C0 + 153) [P, Q],
    doc := "of a map, a measure on its domain and a point: the value at the point of the chosen measurable map that is equal to it almost everywhere for the measure; the value of the map itself where it has no such representative (Mathlib `AEMeasurable.mk`)" },
  { name := phrase!"ae-strongly-measurable representative of $v$ under $v$ at $v$", ty := PQ ⟶ cls (K0 + 19) ⟶ P ⟶ Q, value := .constAt (C0 + 154) [P, Q],
    doc := "of a map, a measure on its domain and a point: the value at the point of the chosen strongly measurable map that is equal to it almost everywhere for the measure; the value of the map itself where it has no such representative (Mathlib `MeasureTheory.AEStronglyMeasurable.mk`)" },
  { name := phrase!"ae-finitely-strongly-measurable representative of $v$ under $v$ at $v$", ty := PQ ⟶ cls (K0 + 19) ⟶ P ⟶ Q, value := .constAt (C0 + 155) [P, Q],
    doc := "of a map, a measure on its domain and a point: the value at the point of the chosen finitely strongly measurable map that is equal to it almost everywhere for the measure; the value of the map itself where it has no such representative (Mathlib `MeasureTheory.AEFinStronglyMeasurable.mk`)" },
  { name := phrase!"system of cliques of size $v$ of $v$", ty := .real ⟶ GR ⟶ (SP ⟶ .prop), value := .constAt (C0 + 136) [P],
    doc := "of a natural number and a simple graph: the finite sets of that many pairwise adjacent vertices (Mathlib `SimpleGraph.cliqueSet`; for a finite type also `SimpleGraph.cliqueFinset`)" },
  { name := phrase!"system of anticliques of size $v$ of $v$", ty := .real ⟶ GR ⟶ (SP ⟶ .prop), value := .constAt (C0 + 137) [P],
    doc := "of a natural number and a simple graph: the finite sets of that many pairwise non-adjacent vertices (Mathlib `SimpleGraph.indepSetSet`; for a finite type also `SimpleGraph.indepFinsetFinset`)" },
  { name := phrase!"normalised elliptic divisibility sequence of $v$ by $v$ over $v$ at $v$", ty := P ⟶ P ⟶ P ⟶ .real ⟶ P, value := .constAt (C0 + 140) [P],
    doc := "of three elements of a commutative ring and an integer: the term at the integer of the normalised elliptic divisibility sequence with `W(2) = b`, `W(3) = c`, `W(4) = d b` (Mathlib `normEDS`)" },
  { name := phrase!"auxiliary elliptic divisibility sequence of $v$ by $v$ over $v$ at $v$", ty := P ⟶ P ⟶ P ⟶ .real ⟶ P, value := .constAt (C0 + 141) [P],
    doc := "of three elements of a commutative ring and an integer: the term at the integer of the sequence from which the normalised elliptic divisibility sequence is obtained by multiplying the even terms by `b` (Mathlib `preNormEDS`)" },
  { name := phrase!"shadow of $v$", ty := (SP ⟶ .prop) ⟶ (SP ⟶ .prop), value := .constAt (C0 + 106) [P],
    doc := "of a set of subsets of a finite type: the sets obtained from a member by removing one element (Mathlib `Finset.shadow`)" },
  { name := phrase!"upper shadow of $v$", ty := (SP ⟶ .prop) ⟶ (SP ⟶ .prop), value := .constAt (C0 + 107) [P],
    doc := "of a set of subsets of a finite type: the sets obtained from a member by adding one element (Mathlib `Finset.upShadow`)" },
  { name := phrase!"shatterer of $v$", ty := (SP ⟶ .prop) ⟶ (SP ⟶ .prop), value := .constAt (C0 + 108) [P],
    doc := "of a set of subsets of a finite type: the sets that it shatters (Mathlib `Finset.shatterer`)" },
  { name := phrase!"slice of $v$ at size $v$", ty := (SP ⟶ .prop) ⟶ .real ⟶ (SP ⟶ .prop), value := .constAt (C0 + 109) [P],
    doc := "of a set of subsets of a finite type and a natural number: the members with that many elements (Mathlib `Finset.slice`)" },
  { name := phrase!"member subfamily of $v$ at $v$", ty := (SP ⟶ .prop) ⟶ P ⟶ (SP ⟶ .prop), value := .constAt (C0 + 110) [P],
    doc := "of a set of subsets of a finite type and an element: the members that contain the element, with the element removed (Mathlib `Finset.memberSubfamily`)" },
  { name := phrase!"excluding subfamily of $v$ at $v$", ty := (SP ⟶ .prop) ⟶ P ⟶ (SP ⟶ .prop), value := .constAt (C0 + 111) [P],
    doc := "of a set of subsets of a finite type and an element: the members that do not contain the element (Mathlib `Finset.nonMemberSubfamily`)" },
  { name := phrase!"system of subsets of size $v$ of the finite set $v$", ty := .real ⟶ SP ⟶ (SP ⟶ .prop), value := .constAt (C0 + 113) [P],
    doc := "of a natural number and a finite subset: its subsets with that many elements (Mathlib `Finset.powersetCard`)" },
  { name := phrase!"centre of mass of $v$ under the weights $v$ over the finite set $v$", ty := PQ ⟶ (P ⟶ .real) ⟶ SP ⟶ Q, value := .constAt (C0 + 114) [P, Q],
    doc := "of a family of points of a real normed space, real weights and a finite set of indices: the sum of the weighted points divided by the sum of the weights (Mathlib `Finset.centerMass`)" },
  { name := phrase!"nodal product of $v$ over the finite set $v$", ty := PQ ⟶ SP ⟶ cls 180 Q, value := .constAt (C0 + 115) [P, Q],
    doc := "of a map into a commutative ring and a finite set of indices: the product of the `X - v i` over the set (Mathlib `Lagrange.nodal`)" },
  { name := phrase!"edge density of $v$ between $v$ and $v$", ty := GR ⟶ SP ⟶ SP ⟶ .real, value := .constAt (C0 + 116) [P],
    doc := "of a simple graph and two finite sets of vertices: the number of pairs of a vertex of each that are adjacent, divided by the number of all such pairs (Mathlib `SimpleGraph.edgeDensity`)" },
  { name := phrase!"chosen element of the nonempty set $v$", ty := SP ⟶ P, value := .constAt (C0 + 117) [P],
    doc := "of a nonempty subset: an element of it (Mathlib `Set.Nonempty.some`, with the hypothesis that it takes as a proof; an arbitrary element where the hypothesis fails)" },
  { name := phrase!"well-founded minimum of $v$", ty := SP ⟶ P, value := .constAt (C0 + 118) [P],
    doc := "of a nonempty subset of a preordered set on which `<` is well-founded: a minimal element of it (Mathlib `Set.IsWF.min`, with the hypothesis that it takes as a proof; an arbitrary element where the hypothesis fails)" },
  { name := phrase!"chosen preimage of $v$ under the surjection $v$", ty := Q ⟶ PQ ⟶ P, value := .constAt (C0 + 119) [P, Q],
    doc := "of a point and a surjective map: a point that the map takes to it (Mathlib `Function.surjInv`, with the hypothesis that it takes as a proof; an arbitrary element where the hypothesis fails)" },
  { name := phrase!"argmin of $v$ on the nonempty set $v$", ty := PQ ⟶ SP ⟶ P, value := .constAt (C0 + 120) [P, Q],
    doc := "of a map into a well-founded ordered set and a nonempty set: a point of the set at which no value on the set is less (Mathlib `Function.argminOn`, with the hypothesis that it takes as a proof; an arbitrary element where the hypothesis fails)" },
  { name := phrase!"fixed point of the contraction $v$", ty := (P ⟶ P) ⟶ P, value := .constAt (C0 + 121) [P],
    doc := "of a contracting map of a nonempty complete metric space to itself: its fixed point (Mathlib `ContractingWith.fixedPoint`, with the hypothesis that it takes as a proof; an arbitrary element where the hypothesis fails)" },
  { name := phrase!"parallelepiped of $v$", ty := PQ ⟶ SQ, value := .constAt (C0 + 122) [P, Q],
    doc := "of a finite family of vectors of a real normed space: the sums of multiples of the vectors by numbers between `0` and `1` (Mathlib `parallelepiped`)" },
  { name := phrase!"seminorm from the bounded function $v$ at $v$", ty := (P ⟶ .real) ⟶ P ⟶ .real, value := .constAt (C0 + 123) [P],
    doc := "of a real function on a commutative ring and an element: the supremum of `f (x y) / f y` over `y` (Mathlib `seminormFromBounded'`)" },
  { name := phrase!"hamming norm of $v$", ty := PQ ⟶ .real, value := .constAt (C0 + 124) [P, Q],
    doc := "of a map from a finite type into a type with zero: the number of indices at which it is not zero (Mathlib `hammingNorm`, for maps into one type)" },
  { name := phrase!"joint image of $v$ and $v$ under $v$", ty := SP ⟶ SQ ⟶ (P ⟶ (Q ⟶ .par 2)) ⟶ (.par 2 ⟶ .prop), value := close <| lamT SP (fun _ => tt) fun s => lamT SQ (fun _ => tt) fun t => lamT (P ⟶ (Q ⟶ .par 2)) (fun _ => tt) fun f => app (app2 (lift (.constAt (C0 + 99) [P, Q, .par 2])) f s) t,
    doc := "of two sets and a map of two arguments, a family of maps: the values at an element of the first and one of the second (Mathlib `Set.image2`)" },
  { name := phrase!"truncation of $v$ at level $v$ at $v$", ty := (P ⟶ .real) ⟶ .real ⟶ P ⟶ .real, value := .constAt (C0 + 103) [P],
    doc := "of a real function, a level `A` and a point: the value at the point where it is between `-A` and `A`, and `0` otherwise (Mathlib `ProbabilityTheory.truncation`)" },
  { name := phrase!"covering index of $v$ by translates of $v$", ty := SP ⟶ SP ⟶ .real, value := .constAt (C0 + 104) [P],
    doc := "of two subsets of a group: the least number of left translates of the second that cover the first (Mathlib `MeasureTheory.Measure.haar.index`)" },
  { name := phrase!"additive covering index of $v$ by translates of $v$", ty := SP ⟶ SP ⟶ .real, value := .constAt (C0 + 105) [P],
    doc := "of two subsets of a group: the least number of left translates of the second that cover the first (Mathlib `MeasureTheory.Measure.haar.addIndex`)" },
  { name := phrase!"upper polar of $v$ under $v$", ty := SP ⟶ (P ⟶ SQ) ⟶ SQ, value := close <| lamT SP (fun _ => tt) fun s => lamT (P ⟶ SQ) (fun _ => tt) fun r => kk2 (C0 + 59) r s,
    doc := "of a set of elements of the first type and a relation between two types: the elements of the second that every element of the set is related to (Mathlib `upperPolar`)" },
  { name := phrase!"lower polar of $v$ under $v$", ty := SQ ⟶ (P ⟶ SQ) ⟶ SP, value := close <| lamT SQ (fun _ => tt) fun t => lamT (P ⟶ SQ) (fun _ => tt) fun r => kk2 (C0 + 60) r t,
    doc := "of a set of elements of the second type and a relation between two types: the elements of the first that are related to every element of the set (Mathlib `lowerPolar`)" },
  { name := phrase!"moved set of $v$", ty := (P ⟶ P) ⟶ SP, value := .constAt (C0 + 72) [P],
    doc := "of a bijection of a finite type: the points that it does not fix (Mathlib `Equiv.Perm.support`)" },
  { name := phrase!"off-diagonal relation of $v$", ty := SP ⟶ RP, value := .constAt (C0 + 48) [P],
    doc := "of a subset: the pairs of two different elements of it, as a relation (Mathlib `Set.offDiag`)" },
  { name := phrase!"relational ball of $v$ under $v$", ty := P ⟶ RP ⟶ SP, value := .constAt (C0 + 49) [P],
    doc := "of a point and a set of pairs given as a relation (an entourage): the points related to the point (Mathlib `UniformSpace.ball x V`)" },
  { name := phrase!"multiplicative antidiagonal relation of $v$ and $v$ at $v$", ty := SP ⟶ SP ⟶ P ⟶ RP, value := .constAt (C0 + 51) [P],
    doc := "of two subsets and an element: the pairs of an element of the first and one of the second whose product (sum) is the element, as a relation (Mathlib `Set.mulAntidiagonal`)" },
  { name := phrase!"additive antidiagonal relation of $v$ and $v$ at $v$", ty := SP ⟶ SP ⟶ P ⟶ RP, value := .constAt (C0 + 52) [P],
    doc := "of two subsets and an element: the pairs of an element of the first and one of the second whose product (sum) is the element, as a relation (Mathlib `Set.antidiagonal`)" },
  { name := phrase!"periodic point set of order $v$ of $v$", ty := .real ⟶ (P ⟶ P) ⟶ SP, value := close <| lamT .real (fun _ => tt) fun n => lamT (P ⟶ P) (fun _ => tt) fun f => k2 (C0 + 21) f n,
    doc := "of a map of a type to itself and a natural number `n`: the points `x` with `f^n x = x` (Mathlib `Function.ptsOfPeriod`)" },
  { name := phrase!"fixed set of $v$ in $v$", ty := Q ⟶ SP ⟶ SP, value := .constAt (C0 + 22) [P, Q],
    doc := "of an element of a group that acts on a set: the points that it fixes (Mathlib `MulAction.fixedBy`)" },
  { name := phrase!"convex combination of $v$ and $v$ with weight $v$", ty := P ⟶ P ⟶ .real ⟶ P, value := .constAt (C0 + 7) [P],
    doc := "of two points of a real convex space and a weight `t` between `0` and `1`: the point with the weights `1 - t` and `t`; the first point for other `t` (Mathlib `Convexity.convexCombPair`)" },
  { name := phrase!"forward difference of $v$ with step $v$ at $v$", ty := PQ ⟶ P ⟶ P ⟶ Q, value := .constAt (C0 + 14) [P, Q],
    doc := "of a map from an additive commutative monoid to an additive abelian group, a step and a point: `f (x + h) - f x` (Mathlib `fwdDiff`)" },
  { name := phrase!"translate of $v$ by $v$ at $v$", ty := PQ ⟶ P ⟶ P ⟶ Q, value := .constAt (C0 + 15) [P, Q],
    doc := "of a map on an additive abelian group, an element and a point: `f (x - a)` (Mathlib `translate`)" },
  { name := phrase!"conjugate negation of $v$ at $v$", ty := PQ ⟶ P ⟶ Q, value := .constAt (C0 + 16) [P, Q],
    doc := "of a map from an additive group to a commutative star ring and a point: the conjugate of `f (-x)` (Mathlib `conjneg`)" },
  { name := phrase!"additive period of $v$ under $v$", ty := P ⟶ Q ⟶ .real, value := close <| lamT P (fun _ => tt) fun x => lamT Q (fun _ => tt) fun g => kk2 (C0 + 17) g x,
    doc := "of a point of a set with an additive action and an element that acts: the least positive `n` with `n • g +ᵥ x = x`, `0` where there is none (Mathlib `AddAction.period`)" },
  { name := phrase!"root of the arborescence $v$", ty := SP ⟶ P, value := .constAt (C0 + 2) [P],
    doc := "of an arborescence: its root (Mathlib `Quiver.root`)" },
  { name := phrase!"value set of $v$ on $v$", ty := (PQ ⟶ .prop) ⟶ SP ⟶ SQ, value := .constAt (C0 + 132) [P, Q],
    doc := "of a set of maps and a subset of their domain: the values of the maps of the set at the points of the subset (Mathlib `Set.seq`)" }
]
-- «SegA: notations»
def methods : List Method := []
end SegA
#guard SegA.K0 == SegA4.K0 + SegA4.classes.length
#guard SegA.C0 == SegA4.C0 + SegA4.table.length

-- The entries of the segments, list by list (definitions of their own, not inlined: the
-- vocabulary below is at the depth that the code generator takes).
namespace Segments
@[noinline] def kinds : List Noun := SegA1.kinds ++ SegB1.kinds ++ SegC1.kinds ++ SegD1.kinds ++ SegA2.kinds ++ SegB2.kinds ++ SegC2.kinds ++ SegD2.kinds ++ SegE2.kinds ++ SegA3.kinds ++ SegB3.kinds ++ SegC3.kinds ++ SegD3.kinds ++ SegE3.kinds ++ SegF3.kinds ++ SegA4.kinds ++ SegA.kinds
@[noinline] def kindMods : List Modifier := SegA1.kindMods ++ SegB1.kindMods ++ SegC1.kindMods ++ SegD1.kindMods ++ SegA2.kindMods ++ SegB2.kindMods ++ SegC2.kindMods ++ SegD2.kindMods ++ SegE2.kindMods ++ SegA3.kindMods ++ SegB3.kindMods ++ SegC3.kindMods ++ SegD3.kindMods ++ SegE3.kindMods ++ SegF3.kindMods ++ SegA4.kindMods ++ SegA.kindMods
@[noinline] def nouns : List Noun := SegA1.nouns ++ SegB1.nouns ++ SegC1.nouns ++ SegD1.nouns ++ SegA2.nouns ++ SegB2.nouns ++ SegC2.nouns ++ SegD2.nouns ++ SegE2.nouns ++ SegA3.nouns ++ SegB3.nouns ++ SegC3.nouns ++ SegD3.nouns ++ SegE3.nouns ++ SegF3.nouns ++ SegA4.nouns ++ SegA.nouns
@[noinline] def mods : List Modifier := SegA1.mods ++ SegB1.mods ++ SegC1.mods ++ SegD1.mods ++ SegA2.mods ++ SegB2.mods ++ SegC2.mods ++ SegD2.mods ++ SegE2.mods ++ SegA3.mods ++ SegB3.mods ++ SegC3.mods ++ SegD3.mods ++ SegE3.mods ++ SegF3.mods ++ SegA4.mods ++ SegA.mods
@[noinline] def notions : List Notion := SegA1.notions ++ SegB1.notions ++ SegC1.notions ++ SegD1.notions ++ SegA2.notions ++ SegB2.notions ++ SegC2.notions ++ SegD2.notions ++ SegE2.notions ++ SegA3.notions ++ SegB3.notions ++ SegC3.notions ++ SegD3.notions ++ SegE3.notions ++ SegF3.notions ++ SegA4.notions ++ SegA.notions
@[noinline] def methods : List Method := SegA1.methods ++ SegB1.methods ++ SegC1.methods ++ SegD1.methods ++ SegA2.methods ++ SegB2.methods ++ SegC2.methods ++ SegD2.methods ++ SegE2.methods ++ SegA3.methods ++ SegB3.methods ++ SegC3.methods ++ SegD3.methods ++ SegE3.methods ++ SegF3.methods ++ SegA4.methods ++ SegA.methods
end Segments

/-- The classes and the constants with those of the segments. -/
def classesAll : List TyCon := classes ++ SegA1.classes ++ SegB1.classes ++ SegC1.classes ++ SegD1.classes ++ SegA2.classes ++ SegB2.classes ++ SegC2.classes ++ SegD2.classes ++ SegE2.classes ++ SegA3.classes ++ SegB3.classes ++ SegC3.classes ++ SegD3.classes ++ SegE3.classes ++ SegF3.classes ++ SegA4.classes ++ SegA.classes
def tableAll : List (Ty × Codes × Codes × List Ty) := table ++ SegA1.table ++ SegB1.table ++ SegC1.table ++ SegD1.table ++ SegA2.table ++ SegB2.table ++ SegC2.table ++ SegD2.table ++ SegE2.table ++ SegA3.table ++ SegB3.table ++ SegC3.table ++ SegD3.table ++ SegE3.table ++ SegF3.table ++ SegA4.table ++ SegA.table

def vocab : Vocab where
  consts := tableAll.map (·.1)
  constNames := tableAll.map (·.2.1)
  constLean := tableAll.map (·.2.2.1)
  constStruct := (List.range tableAll.length).map fun i => ((structures.find? (·.1 == i)).map (·.2)).getD []
  constBuilt := (List.range tableAll.length).map fun i => ((built.find? (·.1 == i)).map (·.2)).getD []
  constQuot := (List.range tableAll.length).map fun i => ((quotientBy.find? (·.1 == i)).map (·.2)).getD []
  -- (the roles of the constants of the types that the reading builds: the inclusion of a
  -- domain; the projections, the pairing and the law of a product)
  constIncl := (List.range tableAll.length).map fun i =>
    if i == 113 then w!"inclusion" else if i == 118 then w!"first" else if i == 119 then w!"second"
    else if i == 120 then w!"pair" else if i == 121 then w!"product" else if i == 114 then w!"domain"
    -- (the structure of a subset from its type, said of the inclusion; of a subset that
    -- carries it; and of a product from its factors, said of the two projections)
    else if i == 31 || i == 32 then w!"induced" else if i == 38 || i == 39 then w!"induced carrier"
    else if i == 82 || i == 94 then w!"carrier" else if i == 122 then w!"product structure"
    -- (indexed sorts: the guard of a sort, and the constants whose Lean meanings take the
    -- indices of their arguments as implicit arguments)
    else if i == SegA4.C0 + 42 then w!"identity" else if SegA4.guards.contains i then w!"guard" else if SegA4.guards2.contains i then w!"guard2" else if SegA4.indexed.contains i then w!"indexed" else []
  constNeeds := (tableAll.zipIdx.filter fun (e, _) => !e.2.2.2.isEmpty).map fun (e, i) => (i, e.2.2.2)
  modules := [w!"Leanify.Library.TypesModel"]
  tycons := classesAll
  -- (the numbers, as the codomain of a map of a type that the article binds)
  -- (and the complex numbers, as the scalars of a space over them)
  tyClasses := [(.real, [cls 12 .real, cls 15 .real, cls 38 .real]), (C, [cls 38 C])]
  types := [w!"\\mathbb{C}"]
  typeLean := [(w!"Complex", w!"Leanify.Types.complexZero")]
  generic := {
    kinds := [
      kind phrase!"set" phrase!"sets" [] "a type (Lean `Type`)",
      -- (no word of an article: the reading of a set of objects as a domain writes it,
      -- `Doc.Notation.domainBinder`)
      kindOf [PItem.w w!"@domain"] [PItem.w w!"@domains"] [] "the domain of a set of objects of another type: a type with its inclusion into that type (`Leanify.Types.Incl`), which the phrase `of @set` names with the set. Where a sentence uses a set `A` of objects of a type of the article as the domain or the codomain of a map (`Let $f\\colon A\\to Y$ be a map.`), the result binds such a type, and the Lean statement has the subtype `↥A`",
      kind phrase!"monoid" phrase!"monoids" [3] "(Mathlib `Monoid`)",
      kind phrase!"group" phrase!"groups" [4] "(Mathlib `Group`)",
      kind phrase!"abelian group" phrase!"abelian groups" [5] "(Mathlib `CommGroup`)",
      kind phrase!"commutative group" phrase!"commutative groups" [5] "(Mathlib `CommGroup`)",
      kind phrase!"ring" phrase!"rings" [10] "with a `1` (Mathlib `Ring`)",
      kind phrase!"commutative ring" phrase!"commutative rings" [11] "(Mathlib `CommRing`)",
      kind phrase!"star ring" phrase!"star rings" [10, 93] "a ring with an involution that reverses products (Mathlib `Ring`, `StarRing`)",
      kind phrase!"commutative star ring" phrase!"commutative star rings" [11, 93] "(Mathlib `CommRing`, `StarRing`)",
      kind phrase!"unital ring" phrase!"unital rings" [10] "a ring with a `1`, as every ring here (Mathlib `Ring`)",
      kind phrase!"field" phrase!"fields" [12] "(Mathlib `Field`)",
      kind phrase!"topological space" phrase!"topological spaces" [13] "(Mathlib `TopologicalSpace`)",
      kind phrase!"space" phrase!"spaces" [13] "a topological space, after an adjective of one: `compact Hausdorff space`",
      kind phrase!"metric space" phrase!"metric spaces" [15] "(Mathlib `MetricSpace`)",
      -- (over the real numbers)
      kindOf phrase!"normed space" phrase!"normed spaces" [cls 26, clsR 27] "over the real numbers (Mathlib `NormedAddCommGroup`, `NormedSpace ℝ`)",
      kindOf phrase!"real normed space" phrase!"real normed spaces" [cls 26, clsR 27] "(Mathlib `NormedAddCommGroup`, `NormedSpace ℝ`)",
      kindOf phrase!"normed vector space" phrase!"normed vector spaces" [cls 26, clsR 27] "over the real numbers",
      kindOf phrase!"banach space" phrase!"banach spaces" [cls 26, clsR 27, cls 29] "a complete normed space over the real numbers (`CompleteSpace`)",
      kindOf phrase!"real banach space" phrase!"real banach spaces" [cls 26, clsR 27, cls 29] "a complete real normed space",
      kindOf phrase!"inner product space" phrase!"inner product spaces" [cls 26, clsR 28] "over the real numbers (Mathlib `InnerProductSpace ℝ`)",
      kindOf phrase!"real inner product space" phrase!"real inner product spaces" [cls 26, clsR 28] "(Mathlib `InnerProductSpace ℝ`)",
      kindOf phrase!"hilbert space" phrase!"hilbert spaces" [cls 26, clsR 28, cls 29] "a complete inner product space over the real numbers",
      kindOf phrase!"real hilbert space" phrase!"real hilbert spaces" [cls 26, clsR 28, cls 29] "a complete real inner product space",
      -- (over a ring or a field that the article binds; over the real numbers)
      kindOver phrase!"affine space" phrase!"affine spaces" [clsOver 179 Q]
        "over an additive group (a vector space) `V` of the article: `an affine space $A$ over $V$`, its points `p`, with `\\operatorname{vadd}(v,p)` the translate of a point by a vector and `\\operatorname{vsub}(p,q)` the vector from `q` to `p` (Mathlib `AddTorsor V A`)",
      kindOver phrase!"action set" phrase!"action sets" [clsOver 178 Q]
        "over a group `G` of the article: `an action set $X$ over $G$`, `a $G$-action set $X$` (a set with an action of `G`; Mathlib `MulAction G X`)",
      kindOver phrase!"module" phrase!"modules" [cls 24, clsOver 35 Q] "over a ring `R` of the article: `a module $M$ over $R$`, `an $R$-module $M$` (Mathlib `AddCommGroup M`, `Module R M`)",
      { kindOver phrase!"vector space" phrase!"vector spaces" [cls 24, clsOver 35 Q] "over a field `K` of the article: `a vector space $V$ over $K$`, `a $K$-vector space $V$`; without one in a `Let` or in the binder that opens a sentence, over a field of its own: `Let $V$ be a vector space.` (Mathlib `AddCommGroup V`, `Module K V`)" with argDefault := [w!"field"] },
      -- (groups, rings and fields with more structure or a property)
      kind phrase!"semigroup" phrase!"semigroups" [79] "(Mathlib `Semigroup`)",
      kind phrase!"commutative monoid" phrase!"commutative monoids" [80] "(Mathlib `CommMonoid`)",
      kind phrase!"abelian monoid" phrase!"abelian monoids" [80] "(Mathlib `CommMonoid`)",
      kind phrase!"division ring" phrase!"division rings" [55] "(Mathlib `DivisionRing`)",
      kind phrase!"skew field" phrase!"skew fields" [55] "(Mathlib `DivisionRing`)",
      kind phrase!"integral domain" phrase!"integral domains" [11, 48] "a commutative ring without zero divisors, with `0 ≠ 1` (Mathlib `CommRing`, `IsDomain`)",
      kind phrase!"domain" phrase!"domains" [10, 48] "a ring without zero divisors, with `0 ≠ 1` (Mathlib `Ring`, `IsDomain`)",
      kind phrase!"principal ideal domain" phrase!"principal ideal domains" [11, 48, 52] "(Mathlib `CommRing`, `IsDomain`, `IsPrincipalIdealRing`)",
      kind phrase!"unique factorization domain" phrase!"unique factorization domains" [11, 48, 53] "(Mathlib `CommRing`, `IsDomain`, `UniqueFactorizationMonoid`)",
      kind phrase!"factorial ring" phrase!"factorial rings" [11, 48, 53] "a unique factorization domain",
      kind phrase!"euclidean domain" phrase!"euclidean domains" [59] "(Mathlib `EuclideanDomain`)",
      kind phrase!"local ring" phrase!"local rings" [11, 49] "a commutative ring with one maximal ideal (Mathlib `CommRing`, `IsLocalRing`)",
      -- (topological spaces by a property, and spaces with an algebraic structure)
      kind phrase!"polish space" phrase!"polish spaces" [13, 72] "(Mathlib `PolishSpace`)",
      kind phrase!"baire space" phrase!"baire spaces" [13, 74] "(Mathlib `BaireSpace`)",
      kind phrase!"topological group" phrase!"topological groups" [13, 4, 86] "(Mathlib `Group`, `TopologicalSpace`, `IsTopologicalGroup`)",
      kind phrase!"topological ring" phrase!"topological rings" [13, 10, 87] "(Mathlib `Ring`, `TopologicalSpace`, `IsTopologicalRing`)",
      kindOf phrase!"topological vector space" phrase!"topological vector spaces" [cls 24, clsOver 35 .real, cls 13, cls 88, clsR 89]
        "over the real numbers (Mathlib `AddCommGroup`, `Module ℝ`, `TopologicalSpace`, `IsTopologicalAddGroup`, `ContinuousSMul ℝ`)",
      kindOf phrase!"locally convex space" phrase!"locally convex spaces" [cls 24, clsOver 35 .real, cls 13, cls 88, clsR 89, clsR 90]
        "over the real numbers: a topological vector space that is locally convex (Mathlib `LocallyConvexSpace ℝ`)",
      kind phrase!"measurable space" phrase!"measurable spaces" [85] "(Mathlib `MeasurableSpace`)",
      kindOf phrase!"barrelled space" phrase!"barrelled spaces" [cls 24, clsOver 35 .real, cls 13, cls 88, clsR 89, clsR 102]
        "over the real numbers: a topological vector space that is barrelled (Mathlib `BarrelledSpace ℝ`)",
      kind phrase!"locally compact group" phrase!"locally compact groups" [13, 4, 86, 62] "a topological group that is locally compact",
      kind phrase!"compact group" phrase!"compact groups" [13, 4, 86, 16] "a topological group that is compact",
      kind phrase!"profinite group" phrase!"profinite groups" [13, 4, 86, 16, 17, 69]
        "a topological group that is compact, Hausdorff and totally disconnected (the conditions of Mathlib's `ProfiniteGrp`)",
      kind phrase!"stone space" phrase!"stone spaces" [13, 16, 17, 69] "a compact, Hausdorff, totally disconnected space (the conditions of Mathlib's `Profinite`)",
      kind phrase!"profinite space" phrase!"profinite spaces" [13, 16, 17, 69] "a Stone space",
      kind phrase!"ultrametric space" phrase!"ultrametric spaces" [15, 123] "(Mathlib `MetricSpace`, `IsUltrametricDist`)",
      -- (fields and commutative rings by a property)
      kind phrase!"number field" phrase!"number fields" [12, 103] "(Mathlib `Field`, `NumberField`)",
      kind phrase!"ordered field" phrase!"ordered fields" [12, 34, 107] "a field with a linear order that its operations respect (Mathlib `Field`, `LinearOrder`, `IsStrictOrderedRing`)",
      kind phrase!"dedekind domain" phrase!"dedekind domains" [11, 48, 104] "(Mathlib `CommRing`, `IsDedekindDomain`)",
      kind phrase!"discrete valuation ring" phrase!"discrete valuation rings" [11, 48, 105] "(Mathlib `CommRing`, `IsDomain`, `IsDiscreteValuationRing`)",
      kind phrase!"valuation ring" phrase!"valuation rings" [11, 48, 106] "(Mathlib `CommRing`, `IsDomain`, `ValuationRing`)",
      kind phrase!"bézout domain" phrase!"bézout domains" [11, 48, 118] "(Mathlib `CommRing`, `IsDomain`, `IsBezout`)",
      kind phrase!"bezout domain" phrase!"bezout domains" [11, 48, 118] "(Mathlib `CommRing`, `IsDomain`, `IsBezout`)",
      kind phrase!"regular local ring" phrase!"regular local rings" [11, 49, 50, 122] "(Mathlib `CommRing`, `IsRegularLocalRing`)",
      kind phrase!"heyting algebra" phrase!"heyting algebras" [129] "(Mathlib `HeytingAlgebra`)",
      -- (normed rings and algebras)
      kind phrase!"normed ring" phrase!"normed rings" [91] "(Mathlib `NormedRing`)",
      kind phrase!"normed field" phrase!"normed fields" [39] "(Mathlib `NormedField`)",
      kindOver phrase!"normed algebra" phrase!"normed algebras" [cls 91, clsOver 92 Q] "over a normed field `K` of the article (Mathlib `NormedRing A`, `NormedAlgebra K A`)",
      kindOver phrase!"banach algebra" phrase!"banach algebras" [cls 91, clsOver 92 Q, cls 29] "over a normed field `K` of the article: a complete normed algebra",
      kindOf phrase!"real normed algebra" phrase!"real normed algebras" [cls 91, clsOver 92 .real] "(Mathlib `NormedRing`, `NormedAlgebra ℝ`)",
      kindOf phrase!"real banach algebra" phrase!"real banach algebras" [cls 91, clsOver 92 .real, cls 29] "a complete real normed algebra",
      kindOf phrase!"complex normed algebra" phrase!"complex normed algebras" [cls 91, clsOver 92 C] "(Mathlib `NormedRing`, `NormedAlgebra ℂ`)",
      kindOf phrase!"complex banach algebra" phrase!"complex banach algebras" [cls 91, clsOver 92 C, cls 29] "a complete complex normed algebra",
      kindOf [PItem.m cstar, PItem.w w!"-", PItem.w w!"algebra"] [PItem.m cstar, PItem.w w!"-", PItem.w w!"algebras"]
        [cls 91, clsOver 92 C, cls 29, cls 93, cls 94, clsOver 95 C]
        "`$C^*$-algebra`: a complete complex normed algebra with a star for which `‖a* a‖ = ‖a‖²` (Mathlib `NormedRing`, `NormedAlgebra ℂ`, `CompleteSpace`, `StarRing`, `CStarRing`, `StarModule ℂ`)",
      kindOf [PItem.m cstarBraced, PItem.w w!"-", PItem.w w!"algebra"] [PItem.m cstarBraced, PItem.w w!"-", PItem.w w!"algebras"]
        [cls 91, clsOver 92 C, cls 29, cls 93, cls 94, clsOver 95 C] "as `$C^*$-algebra`",
      -- (lattices)
      kind phrase!"lattice" phrase!"lattices" [81] "(Mathlib `Lattice`)",
      kind phrase!"distributive lattice" phrase!"distributive lattices" [82] "(Mathlib `DistribLattice`)",
      kind phrase!"complete lattice" phrase!"complete lattices" [83] "(Mathlib `CompleteLattice`)",
      kind phrase!"boolean algebra" phrase!"boolean algebras" [84] "(Mathlib `BooleanAlgebra`)",
      -- (Lie algebras)
      kindOver phrase!"lie algebra" phrase!"lie algebras" [cls 96, clsOver 97 Q] "over a commutative ring or a field `K` of the article: `a Lie algebra $L$ over $K$` (Mathlib `LieRing L`, `LieAlgebra K L`)",
      kind phrase!"lie ring" phrase!"lie rings" [96] "(Mathlib `LieRing`)",
      -- (over the complex numbers)
      kindOf phrase!"complex vector space" phrase!"complex vector spaces" [cls 24, clsOver 35 C] "over the complex numbers (Mathlib `AddCommGroup V`, `Module ℂ V`)",
      kindOf phrase!"complex normed space" phrase!"complex normed spaces" [cls 26, clsOver 40 C] "(Mathlib `NormedAddCommGroup`, `NormedSpace ℂ`)",
      kindOf phrase!"complex banach space" phrase!"complex banach spaces" [cls 26, clsOver 40 C, cls 29] "a complete complex normed space",
      kindOf phrase!"complex inner product space" phrase!"complex inner product spaces" [cls 26, clsOver 41 C] "(Mathlib `InnerProductSpace ℂ`)",
      kindOf phrase!"complex hilbert space" phrase!"complex hilbert spaces" [cls 26, clsOver 41 C, cls 29] "a complete complex inner product space",
      kindOver phrase!"algebra" phrase!"algebras" [cls 10, clsOver 37 Q] "over a commutative ring or a field `K` of the article: `an algebra $A$ over $K$`, `a $K$-algebra $A$` (Mathlib `Ring A`, `Algebra K A`)",
      kindOver phrase!"commutative algebra" phrase!"commutative algebras" [cls 11, clsOver 37 Q] "(Mathlib `CommRing A`, `Algebra K A`)",
      kindOf phrase!"real vector space" phrase!"real vector spaces" [cls 24, clsOver 35 .real] "over the real numbers (Mathlib `AddCommGroup V`, `Module ℝ V`)",
      -- (orders)
      kind phrase!"preordered set" phrase!"preordered sets" [32] "(Mathlib `Preorder`)",
      kind phrase!"partially ordered set" phrase!"partially ordered sets" [33] "(Mathlib `PartialOrder`)",
      kind phrase!"poset" phrase!"posets" [33] "(Mathlib `PartialOrder`)",
      kind phrase!"totally ordered set" phrase!"totally ordered sets" [34] "(Mathlib `LinearOrder`)",
      kind phrase!"linearly ordered set" phrase!"linearly ordered sets" [34] "(Mathlib `LinearOrder`)",
      kind phrase!"well-ordered set" phrase!"well-ordered sets" [34, 141] "a totally ordered set in which every nonempty subset has a least element (Mathlib `LinearOrder`, `WellFoundedLT`)",
      kind phrase!"complete linear order" phrase!"complete linear orders" [146] "a totally ordered set in which every subset has a supremum and an infimum (Mathlib `CompleteLinearOrder`)",
      kind phrase!"join-semilattice" phrase!"join-semilattices" [149] "a partially ordered set in which every two elements have a join (Mathlib `SemilatticeSup`)",
      kind phrase!"meet-semilattice" phrase!"meet-semilattices" [150] "a partially ordered set in which every two elements have a meet (Mathlib `SemilatticeInf`)",
      kind phrase!"finite index set" phrase!"finite index sets" [182, 183] "a finite type with decidable equality, to index the rows and columns of matrices (Mathlib `Fintype`, `DecidableEq`)",
      kind phrase!"directed set" phrase!"directed sets" [30, 164] "an ordered set in which every two elements have a common upper bound (Mathlib `LE`, `IsDirectedOrder`)",
      kind phrase!"additive abelian group" phrase!"additive abelian groups" [24] "a type with `+`, `0` and `-` that satisfy the laws of an abelian group (Mathlib `AddCommGroup`)",
      kind phrase!"monoid with zero" phrase!"monoids with zero" [185] "a monoid with an element `0` that absorbs: `0 * a = 0 = a * 0` (Mathlib `MonoidWithZero`)",
      kind phrase!"group with zero" phrase!"groups with zero" [186] "a monoid with zero in which every element but `0` has an inverse, and `0 ≠ 1` (Mathlib `GroupWithZero`)",
      kind phrase!"conditionally complete lattice" phrase!"conditionally complete lattices" [207] "a lattice in which every nonempty set that is bounded above has a supremum, and dually (Mathlib `ConditionallyCompleteLattice`)",
      kind phrase!"normed division ring" phrase!"normed division rings" [208] "a division ring with a multiplicative norm (Mathlib `NormedDivisionRing`)",
      kind phrase!"nonunital normed ring" phrase!"nonunital normed rings" [209] "`non-unital normed ring`: a ring that need not have a `1`, with a submultiplicative norm (Mathlib `NonUnitalNormedRing`)",
      kind phrase!"seminormed additive group" phrase!"seminormed additive groups" [210] "an additive group, not necessarily commutative, with a seminorm (Mathlib `SeminormedAddGroup`)",
      kind phrase!"extended metric space" phrase!"extended metric spaces" [211] "a set with a distance that may be infinite (Mathlib `EMetricSpace`)",
      kind phrase!"magma with zero" phrase!"magmas with zero" [212] "a set with a multiplication and an element `0` with `0 * a = 0 = a * 0` (Mathlib `MulZeroClass`)",
      kind phrase!"unital magma with zero" phrase!"unital magmas with zero" [213] "a unital magma with an absorbing `0` (Mathlib `MulZeroOneClass`)",
      kind phrase!"division semiring" phrase!"division semirings" [214] "a semiring in which every element but `0` has an inverse (Mathlib `DivisionSemiring`)",
      kind phrase!"additive semigroup" phrase!"additive semigroups" [215] "a set with an associative addition (Mathlib `AddSemigroup`)",
      kind phrase!"additive commutative semigroup" phrase!"additive commutative semigroups" [216] "(Mathlib `AddCommSemigroup`)",
      kind phrase!"division monoid" phrase!"division monoids" [217] "a monoid with an involutive inverse for which `(a b)⁻¹ = b⁻¹ a⁻¹`, and `a⁻¹ = b` where `a b = 1` (Mathlib `DivisionMonoid`)",
      kind phrase!"subtraction monoid" phrase!"subtraction monoids" [218] "the additive form of a division monoid (Mathlib `SubtractionMonoid`)",
      kind phrase!"generalized boolean algebra" phrase!"generalized boolean algebras" [219] "a distributive lattice with a least element and relative complements (Mathlib `GeneralizedBooleanAlgebra`)",
      kind phrase!"frame" phrase!"frames" [220] "a complete lattice in which binary meets distribute over arbitrary joins (Mathlib `Order.Frame`)",
      kind phrase!"co-heyting algebra" phrase!"co-heyting algebras" [221] "the order dual of a Heyting algebra (Mathlib `CoheytingAlgebra`)",
      kind phrase!"omega-complete partial order" phrase!"omega-complete partial orders" [222] "a partial order in which every increasing sequence has a supremum (Mathlib `OmegaCompletePartialOrder`)",
      kind phrase!"additive monoid with one" phrase!"additive monoids with one" [223] "an additive monoid with an element `1`, and so with the natural numbers in it (Mathlib `AddMonoidWithOne`)",
      kind phrase!"additive group with one" phrase!"additive groups with one" [224] "an additive group with an element `1`, and so with the integers in it (Mathlib `AddGroupWithOne`)",
      kind phrase!"floor ring" phrase!"floor rings" [10, 34, 107, 225] "a linearly ordered ring with a floor function to the integers (Mathlib `Ring`, `LinearOrder`, `IsStrictOrderedRing`, `FloorRing`)",
      kind phrase!"floor semiring" phrase!"floor semirings" [142, 33, 170, 226] "an ordered semiring with a floor function to the natural numbers (Mathlib `FloorSemiring`)",
      kind phrase!"linearly ordered commutative monoid with zero" phrase!"linearly ordered commutative monoids with zero" [227] "(Mathlib `LinearOrderedCommMonoidWithZero`)",
      kind phrase!"linearly ordered commutative group with zero" phrase!"linearly ordered commutative groups with zero" [228] "the value group of a valuation, with `0` (Mathlib `LinearOrderedCommGroupWithZero`)",
      kind phrase!"star additive monoid" phrase!"star additive monoids" [167, 229] "an additive monoid with an involution that respects addition (Mathlib `StarAddMonoid`)",
      kind phrase!"star ordered ring" phrase!"star ordered rings" [10, 93, 33, 230] "a star ring with a partial order in which the nonnegative elements are the sums of elements `a^* a` (Mathlib `StarOrderedRing`)",
      kind phrase!"canonically ordered additive monoid" phrase!"canonically ordered additive monoids" [169, 33, 171, 231] "an ordered commutative additive monoid in which `a ≤ b` exactly when `b = a + c` for some `c` (Mathlib `CanonicallyOrderedAdd`)",
      kindOver phrase!"coalgebra" phrase!"coalgebras" [cls 24, clsOver 35 Q, clsOver 235 Q] "over a commutative ring `R` of the article: a module with a comultiplication and a counit (Mathlib `Coalgebra R A`)",
      kindOver phrase!"bialgebra" phrase!"bialgebras" [cls 10, clsOver 236 Q] "over a commutative ring `R` of the article: an algebra that is a coalgebra, with compatible structures (Mathlib `Bialgebra R A`)",
      kind phrase!"unital magma" phrase!"unital magmas" [205] "a set with a multiplication and an element `1` with `1 * a = a = a * 1` (Mathlib `MulOneClass`)",
      kind phrase!"additive unital magma" phrase!"additive unital magmas" [206] "a set with an addition and an element `0` with `0 + a = a = a + 0` (Mathlib `AddZeroClass`)",
      kind phrase!"commutative monoid with zero" phrase!"commutative monoids with zero" [203] "(Mathlib `CommMonoidWithZero`)",
      kind phrase!"commutative group with zero" phrase!"commutative groups with zero" [204] "a commutative monoid with zero in which every element but `0` has an inverse (Mathlib `CommGroupWithZero`)",
      kind phrase!"nonunital nonassociative semiring" phrase!"nonunital nonassociative semirings" [187] "an additive commutative monoid with a multiplication that distributes and absorbs `0` (Mathlib `NonUnitalNonAssocSemiring`)",
      kind phrase!"nonunital semiring" phrase!"nonunital semirings" [188] "`non-unital semiring`: a semiring that need not have a `1` (Mathlib `NonUnitalSemiring`)",
      kind phrase!"nonassociative semiring" phrase!"nonassociative semirings" [189] "a semiring whose multiplication need not be associative (Mathlib `NonAssocSemiring`)",
      kind phrase!"nonunital nonassociative ring" phrase!"nonunital nonassociative rings" [190] "an additive abelian group with a multiplication that distributes (Mathlib `NonUnitalNonAssocRing`)",
      kind phrase!"nonunital ring" phrase!"nonunital rings" [191] "`non-unital ring`: a ring that need not have a `1` (Mathlib `NonUnitalRing`)",
      kind phrase!"nonassociative ring" phrase!"nonassociative rings" [192] "a ring whose multiplication need not be associative (Mathlib `NonAssocRing`)",
      kind phrase!"extended pseudometric space" phrase!"extended pseudometric spaces" [196] "a set with a distance that may be infinite, and `0` between distinct points (Mathlib `PseudoEMetricSpace`)",
      kind phrase!"pseudometric space" phrase!"pseudometric spaces" [197] "a set with a distance that may be `0` between distinct points (Mathlib `PseudoMetricSpace`)",
      kind phrase!"seminormed group" phrase!"seminormed groups" [198] "an additive abelian group with a seminorm (Mathlib `SeminormedAddCommGroup`)",
      kind phrase!"seminormed ring" phrase!"seminormed rings" [199] "a ring with a submultiplicative seminorm (Mathlib `SeminormedRing`)",
      kind phrase!"conditionally complete linear order" phrase!"conditionally complete linear orders" [200] "a linear order in which every nonempty set that is bounded above has a supremum (Mathlib `ConditionallyCompleteLinearOrder`)",
      kind phrase!"locally finite order" phrase!"locally finite orders" [32, 201] "a preordered set whose intervals `[a, b]` are finite (Mathlib `LocallyFiniteOrder`)",
      kind phrase!"additive monoid" phrase!"additive monoids" [167] "a type with an associative `+` and a `0` (Mathlib `AddMonoid`)",
      kind phrase!"additive group" phrase!"additive groups" [168] "a type with `+`, `0` and `-` that satisfy the laws of a group (Mathlib `AddGroup`)",
      kind phrase!"additive commutative monoid" phrase!"additive commutative monoids" [169] "a type with a commutative `+` and a `0` (Mathlib `AddCommMonoid`)",
      kind phrase!"ordered semiring" phrase!"ordered semirings" [142, 33, 170] "a semiring with a partial order for which addition is monotone and multiplication by nonnegative elements is monotone (Mathlib `Semiring`, `PartialOrder`, `IsOrderedRing`)",
      kind phrase!"ordered additive abelian group" phrase!"ordered additive abelian groups" [24, 33, 171] "an additive abelian group with a partial order for which addition is monotone (Mathlib `AddCommGroup`, `PartialOrder`, `IsOrderedAddMonoid`)",
      kind phrase!"uniform additive group" phrase!"uniform additive groups" [144, 168, 176] "an additive group with a uniformity for which addition and negation are uniformly continuous (Mathlib `UniformSpace`, `AddGroup`, `IsUniformAddGroup`)",
      kind phrase!"uniform group" phrase!"uniform groups" [144, 4, 177] "a group with a uniformity for which multiplication and inversion are uniformly continuous (Mathlib `UniformSpace`, `Group`, `IsUniformGroup`)",
      kind phrase!"ordered commutative monoid" phrase!"ordered commutative monoids" [80, 33, 174] "a commutative monoid with a partial order for which multiplication is monotone (Mathlib `CommMonoid`, `PartialOrder`, `IsOrderedMonoid`)",
      kind phrase!"ordered cancellative additive monoid" phrase!"ordered cancellative additive monoids" [169, 33, 175] "a commutative additive monoid with a partial order for which addition is monotone and cancellative (Mathlib `AddCommMonoid`, `PartialOrder`, `IsOrderedCancelAddMonoid`)",
      kind phrase!"ordered additive monoid" phrase!"ordered additive monoids" [169, 33, 171] "a commutative additive monoid with a partial order for which addition is monotone (Mathlib `AddCommMonoid`, `PartialOrder`, `IsOrderedAddMonoid`)",
      kind phrase!"topological additive monoid" phrase!"topological additive monoids" [13, 167, 172] "an additive monoid with a topology in which the addition is continuous (Mathlib `ContinuousAdd`)",
      kind phrase!"topological semiring" phrase!"topological semirings" [13, 142, 173] "a semiring with a topology in which the addition and the multiplication are continuous (Mathlib `IsTopologicalSemiring`)",
      kind phrase!"successor order" phrase!"successor orders" [32, 165] "a preordered set in which every element has a successor (Mathlib `SuccOrder`)",
      kind phrase!"predecessor order" phrase!"predecessor orders" [32, 166] "a preordered set in which every element has a predecessor (Mathlib `PredOrder`)",
      kind phrase!"ordered topological space" phrase!"ordered topological spaces" [13, 33] "a topological space with a partial order (Mathlib `TopologicalSpace`, `PartialOrder`)",
      -- (semirings, semifields and rings with more structure)
      kind phrase!"semiring" phrase!"semirings" [142] "with a `0` and a `1`, without negatives (Mathlib `Semiring`)",
      kind phrase!"commutative semiring" phrase!"commutative semirings" [143] "(Mathlib `CommSemiring`)",
      kind phrase!"semifield" phrase!"semifields" [148] "a commutative semiring in which every nonzero element has an inverse (Mathlib `Semifield`)",
      kind phrase!"normed commutative ring" phrase!"normed commutative rings" [151] "(Mathlib `NormedCommRing`)",
      kind phrase!"nontrivially normed field" phrase!"nontrivially normed fields" [145] "a normed field with an element of norm other than `0` and `1` (Mathlib `NontriviallyNormedField`)",
      kind phrase!"GCD monoid" phrase!"GCD monoids" [152, 153] "a commutative monoid with zero in which every two elements have a greatest common divisor and a least common multiple (Mathlib `GCDMonoid`)",
      kind phrase!"uniform space" phrase!"uniform spaces" [144] "(Mathlib `UniformSpace`)",
      kind phrase!"Borel space" phrase!"Borel spaces" [13, 85, 158] "a topological space with the measurable structure of its Borel sets (Mathlib `BorelSpace`)",
      kind phrase!"standard Borel space" phrase!"standard Borel spaces" [85, 157] "a measurable space that is the Borel space of a Polish topology (Mathlib `StandardBorelSpace`)",
      kind phrase!"topological monoid" phrase!"topological monoids" [13, 3, 159] "a monoid with a topology in which the multiplication is continuous (Mathlib `ContinuousMul`)"] ++ Segments.kinds
    kindMods := [
      kindAdj phrase!"nonempty" 20 "(Mathlib `Nonempty`)",
      kindAdj phrase!"non-empty" 20 "(Mathlib `Nonempty`)",
      kindAdj phrase!"finite" 21 "(Mathlib `Finite`)",
      kindAdj phrase!"infinite" 22 "(Mathlib `Infinite`)",
      kindAdj phrase!"compact" 16 "(Mathlib `CompactSpace`)",
      kindAdj phrase!"hausdorff" 17 "(Mathlib `T2Space`)",
      -- (the separation axioms by their letters: `a $T_0$-space`, `$X$ is $T_1$`)
      kindAdj [PItem.m [.id [84], .sym 95, .digit 0]] 131 "`$T_0$`: two points with the same neighbourhoods are equal (Mathlib `T0Space`)",
      kindAdj [PItem.m [.id [84], .sym 95, .digit 0], PItem.w w!"-"] 131 "`a $T_0$-space` (Mathlib `T0Space`)",
      kindAdj [PItem.m [.id [84], .sym 95, .digit 1]] 68 "`$T_1$`: the points are closed (Mathlib `T1Space`)",
      kindAdj [PItem.m [.id [84], .sym 95, .digit 1], PItem.w w!"-"] 68 "`a $T_1$-space` (Mathlib `T1Space`)",
      kindAdj [PItem.m [.id [84], .sym 95, .digit 2]] 17 "`$T_2$`: Hausdorff (Mathlib `T2Space`)",
      kindAdj [PItem.m [.id [84], .sym 95, .digit 2], PItem.w w!"-"] 17 "`a $T_2$-space` (Mathlib `T2Space`)",
      kindAdj phrase!"connected" 18 "(Mathlib `ConnectedSpace`)",
      kindAdj phrase!"discrete" 19 "(Mathlib `DiscreteTopology`)",
      kindAdj phrase!"complete" 29 "of a metric space or a normed space (Mathlib `CompleteSpace`)",
      -- (of a group)
      kindAdj phrase!"finitely generated" 42 "of a group (Mathlib `Group.FG`)",
      kindAdj phrase!"cyclic" 43 "of a group (Mathlib `IsCyclic`)",
      kindAdj phrase!"simple" 44 "of a group (Mathlib `IsSimpleGroup`)",
      kindAdj phrase!"nilpotent" 45 "of a group (Mathlib `Group.IsNilpotent`)",
      kindAdj phrase!"solvable" 46 "of a group (Mathlib `Group.IsSolvable`)",
      kindAdj phrase!"soluble" 46 "of a group (Mathlib `Group.IsSolvable`)",
      kindAdj phrase!"finitely presented" 47 "of a group (Mathlib `Group.IsFinitelyPresented`)",
      -- (of a ring, of a field)
      kindAdj phrase!"local" 49 "of a ring (Mathlib `IsLocalRing`)",
      kindAdj phrase!"noetherian" 50 "of a ring (Mathlib `IsNoetherianRing`)",
      kindAdj phrase!"artinian" 51 "of a ring (Mathlib `IsArtinianRing`)",
      kindAdj phrase!"reduced" 54 "of a ring: no nilpotent element but `0` (Mathlib `IsReduced`)",
      kindAdj phrase!"simple" 60 "of a ring (Mathlib `IsSimpleRing`)",
      kindAdj phrase!"semisimple" 61 "of a ring (Mathlib `IsSemisimpleRing`)",
      kindAdj phrase!"algebraically closed" 56 "of a field (Mathlib `IsAlgClosed`)",
      kindAdj phrase!"perfect" 57 "of a field (Mathlib `PerfectField`)",
      { phrase := phrase!"of characteristic zero", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls 58)),
        doc := "of a ring or a field (Mathlib `CharZero`)" },
      -- (of a topological space, of a metric space)
      kindAdj phrase!"locally compact" 62 "(Mathlib `LocallyCompactSpace`)",
      kindAdj phrase!"second countable" 63 "(Mathlib `SecondCountableTopology`)",
      kindAdj phrase!"second-countable" 63 "(Mathlib `SecondCountableTopology`)",
      kindAdj phrase!"first countable" 64 "(Mathlib `FirstCountableTopology`)",
      kindAdj phrase!"first-countable" 64 "(Mathlib `FirstCountableTopology`)",
      kindAdj phrase!"separable" 65 "of a topological space: a countable dense subset (Mathlib `TopologicalSpace.SeparableSpace`)",
      kindAdj phrase!"normal" 66 "of a topological space (Mathlib `NormalSpace`)",
      kindAdj phrase!"regular" 67 "of a topological space (Mathlib `RegularSpace`)",
      kindAdj phrase!"totally disconnected" 69 "(Mathlib `TotallyDisconnectedSpace`)",
      kindAdj phrase!"path-connected" 70 "(Mathlib `PathConnectedSpace`)",
      kindAdj phrase!"path connected" 70 "(Mathlib `PathConnectedSpace`)",
      kindAdj phrase!"locally connected" 71 "(Mathlib `LocallyConnectedSpace`)",
      kindAdj phrase!"polish" 72 "(Mathlib `PolishSpace`)",
      kindAdj phrase!"metrizable" 73 "(Mathlib `TopologicalSpace.MetrizableSpace`)",
      kindAdj phrase!"sigma-compact" 75 "(Mathlib `SigmaCompactSpace`)",
      kindAdj [PItem.m [.cmd w!"sigma"], PItem.w w!"-", PItem.w w!"compact"] 75 "`$\\sigma$-compact` (Mathlib `SigmaCompactSpace`)",
      kindAdj phrase!"lindelöf" 76 "(Mathlib `LindelofSpace`)",
      kindAdj phrase!"lindelof" 76 "(Mathlib `LindelofSpace`)",
      kindAdj phrase!"paracompact" 108 "(Mathlib `ParacompactSpace`)",
      kindAdj phrase!"contractible" 109 "(Mathlib `ContractibleSpace`)",
      kindAdj phrase!"simply connected" 110 "(Mathlib `SimplyConnectedSpace`)",
      kindAdj phrase!"simply-connected" 110 "(Mathlib `SimplyConnectedSpace`)",
      kindAdj phrase!"irreducible" 111 "of a topological space (Mathlib `IrreducibleSpace`)",
      kindAdj phrase!"completely regular" 112 "(Mathlib `CompletelyRegularSpace`)",
      kindAdj phrase!"ultrametric" 123 "of a metric space (Mathlib `IsUltrametricDist`)",
      kindAdj phrase!"sequential" 134 "of a topological space: a set whose sequences have their limits in it is closed (Mathlib `SequentialSpace`)",
      kindAdj phrase!"totally separated" 135 "of a topological space (Mathlib `TotallySeparatedSpace`)",
      kindAdj phrase!"extremally disconnected" 136 "of a topological space: the closure of every open set is open (Mathlib `ExtremallyDisconnected`)",
      kindAdj phrase!"perfectly normal" 137 "of a topological space (Mathlib `PerfectlyNormalSpace`)",
      kindAdj [PItem.m [.id [84], .sym 95, .digit 3]] 138 "`$T_3$`: regular and `$T_0$` (Mathlib `T3Space`)",
      kindAdj [PItem.m [.id [84], .sym 95, .digit 3], PItem.w w!"-"] 138 "`a $T_3$-space` (Mathlib `T3Space`)",
      kindAdj [PItem.m [.id [84], .sym 95, .digit 4]] 139 "`$T_4$`: normal and `$T_1$` (Mathlib `T4Space`)",
      kindAdj [PItem.m [.id [84], .sym 95, .digit 4], PItem.w w!"-"] 139 "`a $T_4$-space` (Mathlib `T4Space`)",
      kindAdj phrase!"quasi-sober" 140 "of a topological space: every irreducible closed set has a generic point (Mathlib `QuasiSober`)",
      kindAdj phrase!"well-founded" 141 "of an ordered set: every nonempty subset has a minimal element (Mathlib `WellFoundedLT`)",
      kindAdj phrase!"empty" 156 "of a type: it has no element (Mathlib `IsEmpty`)",
      kindAdj phrase!"standard Borel" 157 "of a measurable space (Mathlib `StandardBorelSpace`)",
      kindAdj phrase!"Borel" 158 "of a topological space with a measurable structure: the measurable sets are the Borel sets (Mathlib `BorelSpace`)",
      { phrase := phrase!"without zero divisors", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls 160)),
        doc := "of a type with a multiplication and a zero: `a * b = 0` gives `a = 0` or `b = 0` (Mathlib `NoZeroDivisors`)" },
      { phrase := phrase!"without maximal elements", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls 161)),
        doc := "of an ordered set: every element has a larger one (Mathlib `NoMaxOrder`)" },
      { phrase := phrase!"without minimal elements", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls 162)),
        doc := "of an ordered set: every element has a smaller one (Mathlib `NoMinOrder`)" },
      { phrase := phrase!"bounded below", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls 193)),
        doc := "of an ordered set: it has a least element (Mathlib `OrderBot`)" },
      { phrase := phrase!"bounded above", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls 194)),
        doc := "of an ordered set: it has a greatest element (Mathlib `OrderTop`)" },
      kindAdj phrase!"bounded" 195 "of an ordered set: it has a least and a greatest element (Mathlib `BoundedOrder`)",
      kindAdj phrase!"preregular" 232 "of a topological space: two points are topologically indistinguishable or have disjoint neighbourhoods (Mathlib `R1Space`)",
      kindAdj phrase!"pseudometrizable" 233 "of a topological space: its topology is that of a pseudometric (Mathlib `TopologicalSpace.PseudoMetrizableSpace`)",
      { phrase := phrase!"with compact intervals", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls 234)),
        doc := "of an ordered topological space: every closed interval `[a, b]` is compact (Mathlib `CompactIccSpace`)" },
      { phrase := phrase!"carrying the order topology", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls 202)),
        doc := "of an ordered topological space: its open sets are generated by the open rays (Mathlib `OrderTopology`)" },
      kindAdj phrase!"order-closed" 163 "of an ordered topological space: `x ≤ y` is a closed condition on the pair (Mathlib `OrderClosedTopology`)",
      -- (of any type)
      kindAdj phrase!"countable" 113 "(Mathlib `Countable`)",
      kindAdj phrase!"uncountable" 114 "(Mathlib `Uncountable`)",
      kindAdj phrase!"nontrivial" 115 "more than one element (Mathlib `Nontrivial`)",
      kindAdj phrase!"non-trivial" 115 "more than one element (Mathlib `Nontrivial`)",
      -- (of a group, of an ordered field, of a ring, of a lattice)
      kindAdj phrase!"free" 116 "of a group (Mathlib `IsFreeGroup`)",
      kindAdj phrase!"torsion-free" 127 "of a group (Mathlib `IsMulTorsionFree`)",
      kindAdj phrase!"torsion free" 127 "of a group (Mathlib `IsMulTorsionFree`)",
      kindAdj phrase!"archimedean" 117 "of an ordered field (Mathlib `Archimedean`)",
      kindAdj phrase!"separably closed" 119 "of a field (Mathlib `IsSepClosed`)",
      kindAdj phrase!"integrally closed" 124 "of a commutative ring (Mathlib `IsIntegrallyClosed`)",
      kindAdj phrase!"jacobson" 121 "of a commutative ring (Mathlib `IsJacobsonRing`)",
      kindAdj phrase!"modular" 120 "of a lattice (Mathlib `IsModularLattice`)",
      kindAdj phrase!"densely ordered" 128 "of an ordered set (Mathlib `DenselyOrdered`)",
      kindAdj phrase!"proper" 77 "of a metric space: its closed balls are compact (Mathlib `ProperSpace`)",
      kindAdj phrase!"bounded" 78 "of a metric space (Mathlib `BoundedSpace`)",
      { phrase := phrase!"locally convex", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsR 90)),
        doc := "of a topological vector space over the real numbers (Mathlib `LocallyConvexSpace ℝ`)" },
      { phrase := phrase!"barrelled", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsR 102)),
        doc := "of a topological vector space over the real numbers (Mathlib `BarrelledSpace ℝ`)" },
      -- (of a Lie algebra)
      kindAdj phrase!"nilpotent" 98 "of a Lie algebra (Mathlib `LieRing.IsNilpotent`)",
      kindAdj phrase!"solvable" 99 "of a Lie algebra (Mathlib `LieAlgebra.IsSolvable`)",
      -- (of a module over its scalars)
      { phrase := phrase!"free", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver 100 Q)),
        doc := "of a module (Mathlib `Module.Free K V`)" },
      { phrase := phrase!"projective", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver 101 Q)),
        doc := "of a module (Mathlib `Module.Projective K V`)" },
      { phrase := phrase!"flat", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver 125 Q)),
        doc := "of a module over a commutative ring (Mathlib `Module.Flat K V`)" },
      { phrase := phrase!"torsion-free", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver 126 Q)),
        doc := "of a module (Mathlib `Module.IsTorsionFree K V`)" },
      { phrase := phrase!"torsion free", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver 126 Q)),
        doc := "of a module (Mathlib `Module.IsTorsionFree K V`)" },
      { phrase := phrase!"noetherian", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver 154 Q)),
        doc := "of a module: every submodule is finitely generated (Mathlib `IsNoetherian K V`)" },
      { phrase := phrase!"artinian", prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (clsOver 155 Q)),
        doc := "of a module: every descending chain of submodules is eventually constant (Mathlib `IsArtinian K V`)" },
      { phrase := phrase!"finite-dimensional", prenominal := true, ty := .kind 0,
        pred := .lam (.kind 0) .tt (.inst (clsOver 36 Q)),
        doc := "of a module or vector space over the ring or field of its scalars (Mathlib `Module.Finite K V`)" },
      { phrase := phrase!"finite dimensional", prenominal := true, ty := .kind 0,
        pred := .lam (.kind 0) .tt (.inst (clsOver 36 Q)), doc := "(Mathlib `Module.Finite K V`)" },
      -- (said of a type about the structure it has: `$G$ is abelian`. A type that is bound as
      -- an `abelian group` has the class `CommGroup`, by the noun)
      { phrase := phrase!"abelian", prenominal := false, ty := .kind 0,
        pred := .lam (.kind 0) .tt (close <| allT P fun a => allT P fun b => eq (k2 0 a b) (k2 0 b a)),
        doc := "said of a type with a multiplication (`$G$ is abelian`): `∀ a b, a * b = b * a`" },
      { phrase := phrase!"commutative", prenominal := false, ty := .kind 0,
        pred := .lam (.kind 0) .tt (close <| allT P fun a => allT P fun b => eq (k2 0 a b) (k2 0 b a)),
        doc := "said of a type with a multiplication (`$R$ is commutative`): `∀ a b, a * b = b * a`" },
      { phrase := phrase!"abelian", prenominal := true, ty := .kind 0,
        pred := .lam (.kind 0) .tt (close <| allT P fun a => allT P fun b => eq (k2 76 a b) (lift (.numAt 0 P))),
        doc := "of a Lie algebra: `[a,b] = 0` for all `a`, `b` (Mathlib `IsLieAbelian`)" },
      -- (`a ring with identity`, `a commutative ring with $1$`: the ring has its `1`, as every
      -- ring here)
      { phrase := phrase!"with identity", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls 3)),
        doc := "of a ring: it has a `1`, as every ring here (Mathlib `Monoid`)" },
      { phrase := phrase!"with unity", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls 3)), doc := "as `with identity`" },
      { phrase := [PItem.w w!"with", PItem.m [.digit 1]], prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls 3)),
        doc := "`a ring with $1$`: as `with identity`" },
      -- (a group whose multiplication is not commutative)
      { phrase := phrase!"nonabelian", prenominal := true, ty := .kind 0,
        pred := .lam (.kind 0) .tt (close <| not (allT P fun a => allT P fun b => eq (k2 0 a b) (k2 0 b a))),
        doc := "of a group: `a * b ≠ b * a` for some `a`, `b`" },
      { phrase := phrase!"non-abelian", prenominal := true, ty := .kind 0,
        pred := .lam (.kind 0) .tt (close <| not (allT P fun a => allT P fun b => eq (k2 0 a b) (k2 0 b a))),
        doc := "as `nonabelian`" },
      { phrase := phrase!"noncommutative", prenominal := true, ty := .kind 0,
        pred := .lam (.kind 0) .tt (close <| not (allT P fun a => allT P fun b => eq (k2 0 a b) (k2 0 b a))),
        doc := "of a ring: `a * b ≠ b * a` for some `a`, `b`" },
      kindOrder phrase!"of prime order" Numbers.isPrime "of a group: finite, with a prime number of elements",
      kindOrder phrase!"of odd order" oddB "finite, with an odd number of elements",
      kindOrder phrase!"of even order" evenB "finite, with an even number of elements",
      kindOrder phrase!"of squarefree order" squarefreeB "finite, with a number of elements that no square but `1` divides (Mathlib `Squarefree`)",
      -- (the characteristic of a ring or a field)
      kindNum phrase!"of characteristic $v$" (.eq (.constAt 104 [P]) (.loc 1))
        "of a ring or a field: its characteristic is `p` (Mathlib `ringChar R = p`)",
      { phrase := phrase!"of positive characteristic", prenominal := false, ty := .kind 0,
        pred := .lam (.kind 0) .tt (.lt (.num 0) (.constAt 104 [P])), doc := "(Mathlib `0 < ringChar R`)" },
      -- (the number of elements of a type, after its noun)
      -- (with the noun `@domain`: the set that the type is the domain of)
      { phrase := [PItem.w w!"of", PItem.w w!"@set", PItem.v], prenominal := false, ty := .kind 0,
        doc := "the set of objects that a domain is the domain of: the type has an inclusion into the type of these objects (the class `Leanify.Types.Incl`), which is injective and whose values are the elements of the set",
        pred := .lam SQ .tt (.lam (.kind 0) .tt (.and (.inst (clsOver 132 Q))
          (.app (.app (.constAt 114 [P, Q]) (.constAt 113 [P, Q])) (.loc 1)))) },
      kindNum phrase!"of order $v$" (.eq (.app (.constAt 85 [P]) univ) (.loc 1))
        "of a group: it has `n` elements (Mathlib `Nat.card G = n`); with `finite` where `n` may be `0`",
      kindNum phrase!"with $v$ elements" (.eq (.app (.constAt 85 [P]) univ) (.loc 1)) "(Mathlib `Nat.card G = n`)",
      -- (of two types: `$G$ is isomorphic to $H$`, `$G$ and $H$ are isomorphic`)
      kindRel phrase!"isomorphic to $v$" 64 "of two groups: there is an isomorphism of groups between them (Mathlib `Nonempty (G ≃* H)`)",
      kindRel phrase!"isomorphic to $v$" 65 "of two rings (Mathlib `Nonempty (R ≃+* S)`)",
      kindRel phrase!"isomorphic to $v$" 68 "of two modules or vector spaces over the same ring or field (Mathlib `Nonempty (V ≃ₗ[K] W)`)" true,
      kindRel phrase!"isomorphic to $v$" 74 "of two algebras over the same ring or field (Mathlib `Nonempty (A ≃ₐ[K] B)`)" true,
      kindRel phrase!"homeomorphic to $v$" 66 "of two topological spaces (Mathlib `Nonempty (X ≃ₜ Y)`)",
      kindRel phrase!"isometric to $v$" 67 "of two metric spaces: there is a bijective isometry between them (Mathlib `Nonempty (X ≃ᵢ Y)`)"] ++ Segments.kindMods
    nouns := [
      { sing := phrase!"element", plural := phrase!"elements", ty := P, pred := close (lamT P (fun _ => tt) fun _ => tt),
        arg := some ([w!"of"], SP, elemOf), doc := "an element of a type that a sentence binds, or of a set of them: `g ∈ G`" },
      { sing := phrase!"point", plural := phrase!"points", ty := P, pred := close (lamT P (fun _ => tt) fun _ => tt),
        arg := some ([w!"of", w!"in"], SP, elemOf), doc := "a point of a space, or of a subset of it: `x ∈ X`" },
      subsetNoun phrase!"subset" phrase!"subsets" (fun _ => tt) "a set of elements of the type",
      relationNoun phrase!"relation" phrase!"relations" (fun _ => tt) "a relation between the elements of the type, `$R(x,y)$`; bound as the symbol `\\sim` (`Let $\\sim$ be a relation on $X$.`), it is written `$x\\sim y$`",
      operationNoun phrase!"binary operation" phrase!"binary operations" "a map that gives an element of the type for every two of its elements, `$\\star(x,y)$`; bound as an operation symbol (`Let $\\star$ be a binary operation on $X$.`), it is written `$x\\star y$` (Lean `X → X → X`)",
      operationNoun phrase!"operation" phrase!"operations" "a binary operation",
      operationElem phrase!"neutral element" phrase!"neutral elements" (fun o e => allT P fun x => and (eq (app2 o e x) x) (eq (app2 o x e) x))
        "of a binary operation (`a neutral element $e$ for $\\star$`): `∀ x, e ⋆ x = x ∧ x ⋆ e = x`",
      operationElem phrase!"identity element" phrase!"identity elements" (fun o e => allT P fun x => and (eq (app2 o e x) x) (eq (app2 o x e) x))
        "(a neutral element)",
      relationNoun phrase!"preorder" phrase!"preorders" (k1 123) "a relation that is reflexive and transitive (Mathlib `IsPreorder`)",
      relationNoun phrase!"partial order" phrase!"partial orders" (k1 124) "a preorder that is antisymmetric (Mathlib `IsPartialOrder`): `Let $\\preceq$ be a partial order on $X$.`",
      relationNoun phrase!"linear order" phrase!"linear orders" (k1 125) "a partial order in which every two elements are comparable (Mathlib `IsLinearOrder`)",
      relationNoun phrase!"total order" phrase!"total orders" (k1 125) "(a linear order)",
      relationNoun phrase!"strict partial order" phrase!"strict partial orders" (k1 126) "a relation that is irreflexive and transitive (Mathlib `IsStrictOrder`)",
      relationNoun phrase!"equivalence relation" phrase!"equivalence relations" (k1 115) "a relation that is reflexive, symmetric and transitive (Lean `Equivalence`; a variable for one is a `Setoid`)",
      subsetNoun phrase!"open subset" phrase!"open subsets" (k1 6) "(Mathlib `IsOpen`)",
      subsetNoun phrase!"closed subset" phrase!"closed subsets" (k1 7) "(Mathlib `IsClosed`)",
      subsetNoun phrase!"compact subset" phrase!"compact subsets" (k1 8) "(Mathlib `IsCompact`)",
      subsetNoun phrase!"complete subset" phrase!"complete subsets" (k1 185) "of a metric space: every Cauchy sequence in it converges in it (Mathlib `IsComplete`)",
      subsetNoun phrase!"dense subset" phrase!"dense subsets" (k1 9) "(Mathlib `Dense`)",
      { sing := phrase!"square matrix", plural := phrase!"square matrices", ty := MAT, pred := close (lamT MAT (fun _ => tt) fun _ => tt),
        arg := some ([w!"over"], SP, close <| lamT SP (fun _ => tt) fun a => lamT MAT (fun _ => tt) fun _ => allT P fun x => app a x),
        arg2 := some ([w!"indexed", w!"by"], SQ, close <| lamT SQ (fun _ => tt) fun i => lamT MAT (fun _ => tt) fun _ => allT Q fun y => app i y),
        needsArg := true,
        doc := "a square matrix with entries in a ring and rows and columns indexed by a finite type, both of which a sentence binds: `Let $A$ be a square matrix over $R$ indexed by $I$` (Mathlib `A : Matrix I I R`)" },
      { sing := phrase!"simple graph", plural := phrase!"simple graphs", ty := GR, pred := close (lamT GR (fun _ => tt) fun _ => tt),
        arg := some ([w!"on"], SP, close <| lamT SP (fun _ => tt) fun a => lamT GR (fun _ => tt) fun _ => allT P fun x => app a x),
        needsArg := true,
        doc := "a simple graph whose vertices are the elements of a type that a sentence binds: `Let $G$ be a simple graph on $V$` (Mathlib `G : SimpleGraph V`)" },
      { sing := phrase!"clique", plural := phrase!"cliques", ty := SP, pred := close (lamT SP (fun _ => tt) fun _ => tt), needsArg := true,
        arg := some ([w!"in"], GR, close <| lamT GR (fun _ => tt) fun g => lamT SP (fun _ => tt) fun a => k2 223 g a),
        doc := "of a simple graph: a set of vertices any two of which are adjacent (Mathlib `SimpleGraph.IsClique`)" },
      { sing := phrase!"independent set", plural := phrase!"independent sets", ty := SP, pred := close (lamT SP (fun _ => tt) fun _ => tt), needsArg := true,
        arg := some ([w!"in"], GR, close <| lamT GR (fun _ => tt) fun g => lamT SP (fun _ => tt) fun a => k2 224 g a),
        doc := "of a simple graph: a set of vertices no two of which are adjacent (Mathlib `SimpleGraph.IsIndepSet`)" },
      { sing := phrase!"vertex cover", plural := phrase!"vertex covers", ty := SP, pred := close (lamT SP (fun _ => tt) fun _ => tt), needsArg := true,
        arg := some ([w!"of"], GR, close <| lamT GR (fun _ => tt) fun g => lamT SP (fun _ => tt) fun a => k2 225 g a),
        doc := "of a simple graph: a set of vertices that meets every edge (Mathlib `SimpleGraph.IsVertexCover`)" },
      { sing := phrase!"isolated vertex", plural := phrase!"isolated vertices", ty := P, pred := close (lamT P (fun _ => tt) fun _ => tt), needsArg := true,
        arg := some ([w!"of"], GR, close <| lamT GR (fun _ => tt) fun g => lamT P (fun _ => tt) fun x => k2 236 g x),
        doc := "of a simple graph: a vertex adjacent to no vertex (Mathlib `SimpleGraph.IsIsolated`)" },
      { sing := phrase!"universal vertex", plural := phrase!"universal vertices", ty := P, pred := close (lamT P (fun _ => tt) fun _ => tt), needsArg := true,
        arg := some ([w!"of"], GR, close <| lamT GR (fun _ => tt) fun g => lamT P (fun _ => tt) fun x => k2 237 g x),
        doc := "of a simple graph: a vertex adjacent to every other vertex (Mathlib `SimpleGraph.IsUniversal`)" },
      { sing := phrase!"root", plural := phrase!"roots", ty := P, pred := close (lamT P (fun _ => tt) fun _ => tt), needsArg := true,
        arg := some ([w!"of"], POL, close <| lamT POL (fun _ => tt) fun f => lamT P (fun _ => tt) fun x => k2 219 f x),
        doc := "of a polynomial over a commutative ring: an element of the ring where its value is `0` (Mathlib `Polynomial.IsRoot`)" },
      { sing := phrase!"polynomial", plural := phrase!"polynomials", ty := POL, pred := close (lamT POL (fun _ => tt) fun _ => tt),
        arg := some ([w!"over", w!"with coefficients in"], SP, close <| lamT SP (fun _ => tt) fun a => lamT POL (fun _ => tt) fun _ => allT P fun x => app a x),
        needsArg := true,
        doc := "a polynomial in one variable over a ring that a sentence binds: `Let $f$ be a polynomial over $R$` (Mathlib `f : Polynomial R`)" },
      { sing := phrase!"topology", plural := phrase!"topologies", ty := TOP, pred := close (lamT TOP (fun _ => tt) fun _ => tt),
        arg := some ([w!"on"], SP, onAll), needsArg := true,
        doc := "a topology on a type that a sentence binds, as a variable: `Let $\\tau$ be a topology on $X$` (Mathlib `τ : TopologicalSpace X`)" },
      -- the elements of an ordered set that bound a subset
      boundNoun phrase!"upper bound" phrase!"upper bounds" (fun a x => app (k1 45 a) x) "of a subset of an ordered set (Mathlib `upperBounds`)",
      boundNoun phrase!"lower bound" phrase!"lower bounds" (fun a x => app (k1 46 a) x) "(Mathlib `lowerBounds`)",
      boundNoun phrase!"least upper bound" phrase!"least upper bounds" (k2 47) "(Mathlib `IsLUB`)",
      boundNoun phrase!"supremum" phrase!"suprema" (k2 47) "a least upper bound (Mathlib `IsLUB`)",
      boundNoun phrase!"greatest lower bound" phrase!"greatest lower bounds" (k2 48) "(Mathlib `IsGLB`)",
      boundNoun phrase!"infimum" phrase!"infima" (k2 48) "a greatest lower bound (Mathlib `IsGLB`)",
      boundNoun phrase!"greatest element" phrase!"greatest elements" (k2 49) "an element of the set that is an upper bound of it (Mathlib `IsGreatest`)",
      boundNoun phrase!"least element" phrase!"least elements" (k2 50) "(Mathlib `IsLeast`)",
      -- the sequences of elements of a type, and their limits
      seqNoun phrase!"sequence" phrase!"sequences" [w!"in"]
        "of elements of a type that a sentence binds, or of a subset of it: `Let $(x_n)$ be a sequence in $X$`, a function of the natural numbers (Mathlib `ℕ → X`)",
      seqNoun phrase!"sequence of elements" phrase!"sequences of elements" [w!"of"] "as `sequence in`",
      seqNoun phrase!"sequence of points" phrase!"sequences of points" [w!"of", w!"in"] "as `sequence in`",
      { sing := phrase!"limit", plural := phrase!"limits", ty := P, pred := close (lamT P (fun _ => tt) fun _ => tt), needsArg := true,
        arg := some ([w!"of"], SEQ, close <| lamT SEQ (fun _ => tt) fun x => lamT P (fun _ => tt) fun a => k2 69 x a),
        doc := "of a sequence in a topological space: a point that it converges to (Mathlib `Filter.Tendsto x atTop (nhds a)`)" },
      -- the subsets of a module or vector space over the ring or field of its scalars
      subsetNoun phrase!"subspace" phrase!"subspaces" (kk1 59) "of a vector space: a subset that is a `Submodule K V` of Mathlib",
      subsetNoun phrase!"linear subspace" phrase!"linear subspaces" (kk1 59) "(Mathlib `Submodule K V`)",
      subsetNoun phrase!"submodule" phrase!"submodules" (kk1 59) "of a module (Mathlib `Submodule R M`)",
      subsetNoun phrase!"basis" phrase!"bases" (kk1 62) "a linearly independent subset that spans the space",
      subsetNoun phrase!"antichain" phrase!"antichains" (k1 284) "of an ordered set: no two distinct elements are comparable (Mathlib `IsAntichain (· ≤ ·)`)",
      { sing := phrase!"specialization", plural := phrase!"specializations", ty := P, pred := close (lamT P (fun _ => tt) fun _ => tt), needsArg := true,
        arg := some ([w!"of"], P, close <| lamT P (fun _ => tt) fun x => lamT P (fun _ => tt) fun y => k2 282 x y),
        doc := "of a point of a topological space: a point in the closure of that point (Mathlib `x ⤳ y`, of `y`, a specialization of `x`)" },
      elemNoun phrase!"atom" phrase!"atoms" (k1 273) "of an ordered set with a least element: an element other than the least with nothing but the least below it (Mathlib `IsAtom`)",
      elemNoun phrase!"coatom" phrase!"coatoms" (k1 274) "of an ordered set with a greatest element: the dual of an atom (Mathlib `IsCoatom`)",
      elemNoun phrase!"successor limit" phrase!"successor limits" (k1 275) "of an ordered set: an element that is not minimal and covers no element (Mathlib `Order.IsSuccLimit`)",
      elemNoun phrase!"successor prelimit" phrase!"successor prelimits" (k1 276) "of an ordered set: an element that covers no element (Mathlib `Order.IsSuccPrelimit`)",
      elemNoun phrase!"predecessor limit" phrase!"predecessor limits" (k1 277) "of an ordered set: an element that is not maximal and is covered by no element (Mathlib `Order.IsPredLimit`)",
      elemNoun phrase!"predecessor prelimit" phrase!"predecessor prelimits" (k1 278) "of an ordered set: an element that is covered by no element (Mathlib `Order.IsPredPrelimit`)",
      mapNoun phrase!"uniform embedding" phrase!"uniform embeddings" (kk1 287) "of a map between uniform spaces: injective, and the uniformity of the domain is the pullback of that of the codomain (Mathlib `IsUniformEmbedding`)",
      subsetNoun phrase!"upper set" phrase!"upper sets" (k1 146) "of an ordered set: with each element, every larger one (Mathlib `IsUpperSet`)",
      subsetNoun phrase!"lower set" phrase!"lower sets" (k1 147) "of an ordered set: with each element, every smaller one (Mathlib `IsLowerSet`)",
      subsetNoun phrase!"down-set" phrase!"down-sets" (k1 147) "(a lower set)",
      subsetNoun phrase!"up-set" phrase!"up-sets" (k1 146) "(an upper set)",
      subsetNoun phrase!"measurable subset" phrase!"measurable subsets" (k1 77) "of a measurable space (Mathlib `MeasurableSet`)",
      subsetNoun phrase!"measurable set" phrase!"measurable sets" (k1 77) "(Mathlib `MeasurableSet`)",
      subsetNoun phrase!"subalgebra" phrase!"subalgebras" (kk1 73) "of an algebra: a subset that is a `Subalgebra K A` of Mathlib",
      -- the subsets of a group and of a ring that Mathlib has as structures
      subsetNoun phrase!"subgroup" phrase!"subgroups" (k1 82) "of a group, or of a subgroup of it: a subset that is a `Subgroup G` of Mathlib",
      subsetNoun phrase!"subring" phrase!"subrings" (k1 94) "of a ring: a subset that is a `Subring R` of Mathlib",
      elemNoun phrase!"idempotent" phrase!"idempotents" (fun x => eq (k2 0 x x) x) "an element with `x * x = x`",
      relNoun phrase!"normal subgroup" phrase!"normal subgroups" (k2 83)
        "of a group `G` (Mathlib `Subgroup.Normal`), or of a subgroup `H` of it: a subgroup inside `H` that the conjugation by every element of `H` keeps",
      relElemNoun phrase!"extreme point" phrase!"extreme points" (fun a x => app (k1 171 a) x)
        "of a set of a real normed space: a point of the set that is no inner point of a segment in the set (Mathlib `Set.extremePoints ℝ`)",
      relNoun phrase!"complement" phrase!"complements" (fun a h => k2 169 h a)
        "of a set `B` in the type (Mathlib `IsCompl`): a set that meets `B` in nothing and joins it to the whole type",
      -- (`proper` is said of the set that the complement names: not all of it)
      relNoun phrase!"proper subset" phrase!"proper subsets" (fun a h => and (allT P fun x => imp (app h x) (app a x)) (not (allT P fun x => imp (app a x) (app h x))))
        "a subset of the set, and not all of it",
      relNoun phrase!"proper subgroup" phrase!"proper subgroups"
        (fun a h => and (k1 82 h) (and (allT P fun x => imp (app h x) (app a x)) (not (allT P fun x => imp (app a x) (app h x)))))
        "a subgroup inside the group or subgroup, and not all of it",
      relNoun phrase!"proper normal subgroup" phrase!"proper normal subgroups"
        (fun a h => and (k2 83 a h) (not (allT P fun x => imp (app a x) (app h x)))) "a normal subgroup, and not all of the group",
      relNoun phrase!"proper ideal" phrase!"proper ideals"
        (fun a h => and (k2 90 a h) (not (allT P fun x => imp (app a x) (app h x)))) "an ideal, and not all of the ring",
      relNoun phrase!"ideal" phrase!"ideals" (k2 90)
        "of a ring: an additive subgroup that the multiplication by every element keeps, from both sides (of a commutative ring: Mathlib `Ideal R`); of a subring, with the elements of the subring",
      relNoun phrase!"prime ideal" phrase!"prime ideals" (k2 91) "of a commutative ring (Mathlib `Ideal.IsPrime`)",
      relNoun phrase!"maximal ideal" phrase!"maximal ideals" (k2 92) "of a commutative ring (Mathlib `Ideal.IsMaximal`)",
      subsetNoun phrase!"orthonormal subset" phrase!"orthonormal subsets" (k1 105) "of an inner product space (Mathlib `Orthonormal`)",
      subsetNoun phrase!"orthonormal set" phrase!"orthonormal sets" (k1 105) "(Mathlib `Orthonormal`)",
      relElemNoun phrase!"unit" phrase!"units" (k2 99)
        "of a ring or a monoid: an element with an inverse (Mathlib `IsUnit`); of a subring, with its inverse in the subring",
      -- the maps between two types (`$f\colon X\to Y$`; a map into the numbers, `$f\colon X\to\mathbb{R}$`)
      mapNoun phrase!"map" phrase!"maps" (fun _ => tt) "a map from one type to another, where its signature was stated before: `$f$ is an open map`",
      mapNoun phrase!"function" phrase!"functions" (fun _ => tt) "as `map`",
      mapNoun phrase!"injection" phrase!"injections" (kk1 24) "(Mathlib `Function.Injective`)",
      mapNoun phrase!"surjection" phrase!"surjections" (kk1 25) "(Mathlib `Function.Surjective`)",
      mapNoun phrase!"bijection" phrase!"bijections" (kk1 26) "(Mathlib `Function.Bijective`)",
      mapNoun phrase!"homeomorphism" phrase!"homeomorphisms" (kk1 30) "of topological spaces (Mathlib `IsHomeomorph`)",
      mapNoun phrase!"topological embedding" phrase!"topological embeddings" (kk1 31) "(Mathlib `Topology.IsEmbedding`)",
      mapNoun phrase!"isometry" phrase!"isometries" (kk1 32) "of metric spaces: it keeps the distances (Mathlib `Isometry`)",
      mapNoun phrase!"isometric embedding" phrase!"isometric embeddings" (kk1 32) "a map of metric spaces that keeps the distances (Mathlib `Isometry`)",
      mapNoun phrase!"Lipschitz map" phrase!"Lipschitz maps" (kk1 106) "of metric spaces: `d(f x, f y) ≤ K d(x, y)` for some `K` (Mathlib `LipschitzWith`)",
      mapNoun phrase!"Lipschitz function" phrase!"Lipschitz functions" (kk1 106) "(Mathlib `LipschitzWith`)",
      mapNoun phrase!"contraction" phrase!"contractions" (kk1 107) "of metric spaces: Lipschitz with a constant less than `1`",
      -- (a map of a type into itself)
      { sing := phrase!"endomorphism", plural := phrase!"endomorphisms", ty := P ⟶ P,
        pred := close (lamT (P ⟶ P) (fun _ => tt) fun f => app (lift (.constAt 38 [P, P])) f),
        doc := "of a group: a homomorphism from it to itself" },
      { sing := phrase!"automorphism", plural := phrase!"automorphisms", ty := P ⟶ P,
        pred := close (lamT (P ⟶ P) (fun _ => tt) fun f => and (app (lift (.constAt 38 [P, P])) f) (app (lift (.constAt 26 [P, P])) f)),
        doc := "of a group: a bijective homomorphism from it to itself" },
      mapNoun phrase!"monoid homomorphism" phrase!"monoid homomorphisms" (kk1 37)
        "of monoids: `f` is the map of a `M →* N` of Mathlib (`f 1 = 1` and `f (x * y) = f x * f y`)",
      mapNoun phrase!"homomorphism" phrase!"homomorphisms" (kk1 38) "of groups: `f` is the map of a `G →* H` of Mathlib",
      mapNoun phrase!"group homomorphism" phrase!"group homomorphisms" (kk1 38) "`f` is the map of a `G →* H` of Mathlib",
      mapNoun phrase!"homomorphism of groups" phrase!"homomorphisms of groups" (kk1 38) "`f` is the map of a `G →* H` of Mathlib",
      mapNoun phrase!"isomorphism of groups" phrase!"isomorphisms of groups" (fun f => and (kk1 38 f) (kk1 26 f)) "a bijective homomorphism of groups",
      mapNoun phrase!"homomorphism of rings" phrase!"homomorphisms of rings" (kk1 39) "`f` is the map of a `R →+* S` of Mathlib",
      mapNoun phrase!"isomorphism of rings" phrase!"isomorphisms of rings" (fun f => and (kk1 39 f) (kk1 26 f)) "a bijective homomorphism of rings",
      mapNoun phrase!"isomorphism" phrase!"isomorphisms" (fun f => and (kk1 38 f) (kk1 26 f)) "of groups: a bijective homomorphism",
      mapNoun phrase!"group isomorphism" phrase!"group isomorphisms" (fun f => and (kk1 38 f) (kk1 26 f)) "a bijective group homomorphism",
      mapNoun phrase!"homomorphism" phrase!"homomorphisms" (kk1 39) "of rings: `f` is the map of a `R →+* S` of Mathlib",
      mapNoun phrase!"ring homomorphism" phrase!"ring homomorphisms" (kk1 39) "`f` is the map of a `R →+* S` of Mathlib",
      mapNoun phrase!"isomorphism" phrase!"isomorphisms" (fun f => and (kk1 39 f) (kk1 26 f)) "of rings: a bijective homomorphism",
      mapNoun phrase!"algebra homomorphism" phrase!"algebra homomorphisms" (fun f => app (lift (.constAt 72 [P, Q, .par 2])) f)
        "of algebras over the same ring or field `K`: `f` is the map of an `A →ₐ[K] B` of Mathlib",
      mapNoun phrase!"homomorphism of algebras" phrase!"homomorphisms of algebras" (fun f => app (lift (.constAt 72 [P, Q, .par 2])) f)
        "`f` is the map of an `A →ₐ[K] B` of Mathlib",
      mapNoun phrase!"algebra isomorphism" phrase!"algebra isomorphisms" (fun f => and (app (lift (.constAt 72 [P, Q, .par 2])) f) (kk1 26 f))
        "a bijective algebra homomorphism",
      mapNoun phrase!"ring isomorphism" phrase!"ring isomorphisms" (fun f => and (kk1 39 f) (kk1 26 f)) "a bijective ring homomorphism",
      mapNoun phrase!"inducing map" phrase!"inducing maps" (kk1 149) "of topological spaces: the topology of the domain is induced by the map (Mathlib `Topology.IsInducing`)",
      mapNoun phrase!"measurable embedding" phrase!"measurable embeddings" (kk1 150) "of measurable spaces: injective, measurable, and measurable sets go to measurable sets (Mathlib `MeasurableEmbedding`)",
      mapNoun phrase!"open embedding" phrase!"open embeddings" (kk1 137) "of topological spaces: an embedding with an open range (Mathlib `Topology.IsOpenEmbedding`)",
      mapNoun phrase!"closed embedding" phrase!"closed embeddings" (kk1 138) "of topological spaces: an embedding with a closed range (Mathlib `Topology.IsClosedEmbedding`)",
      mapNoun phrase!"quotient map" phrase!"quotient maps" (kk1 139) "of topological spaces: surjective, and a set is open where its preimage is (Mathlib `Topology.IsQuotientMap`)",
      mapNoun phrase!"proper map" phrase!"proper maps" (kk1 140) "of topological spaces: continuous, and the preimage of a compact set behaves as Mathlib's `IsProperMap` says",
      mapNoun phrase!"local homeomorphism" phrase!"local homeomorphisms" (kk1 141) "of topological spaces: every point has an open neighbourhood on which it is a homeomorphism onto an open set (Mathlib `IsLocalHomeomorph`)"] ++ Segments.nouns
    mods := [
      { phrase := phrase!"symmetric", prenominal := true, ty := MAT, pred := close <| lamT MAT (fun _ => tt) (fun a => app (lift (.constAt 244 [P, Q])) a),
        doc := "of a square matrix: equal to its transpose (Mathlib `Matrix.IsSymm`)" },
      { phrase := phrase!"Hermitian", prenominal := true, ty := MAT, pred := close <| lamT MAT (fun _ => tt) (fun a => app (lift (.constAt 248 [P, Q])) a),
        doc := "of a square matrix over a star ring: equal to its conjugate transpose (Mathlib `Matrix.IsHermitian`)" },
      { phrase := phrase!"diagonal", prenominal := true, ty := MAT, pred := close <| lamT MAT (fun _ => tt) (fun a => app (lift (.constAt 249 [P, Q])) a),
        doc := "of a square matrix: its entries off the diagonal are `0` (Mathlib `Matrix.IsDiag`)" },
      { phrase := phrase!"nondegenerate", prenominal := true, ty := MAT, pred := close <| lamT MAT (fun _ => tt) (fun a => app (lift (.constAt 251 [P, Q])) a),
        doc := "of a square matrix over a commutative ring: only the zero vector is sent to zero by every pairing with it (Mathlib `Matrix.Nondegenerate`)" },
      { phrase := phrase!"invertible", prenominal := true, ty := MAT, pred := close <| lamT MAT (fun _ => tt) (fun a => app (lift (.constAt 252 [P, Q])) a),
        doc := "of a square matrix over a commutative ring: a unit of the matrix ring (Mathlib `IsUnit A`)" },
      { phrase := phrase!"adjacent to $v$ in $v$", prenominal := false, ty := P,
        pred := close <| lamT P (fun _ => tt) fun w => lamT GR (fun _ => tt) fun g => lamT P (fun _ => tt) fun v => app (k2 222 g v) w,
        doc := "of two vertices of a simple graph: joined by an edge (Mathlib `G.Adj v w`)" },
      { phrase := phrase!"preconnected", prenominal := true, ty := GR, pred := close <| lamT GR (fun _ => tt) (k1 226),
        doc := "of a simple graph: any two vertices are joined by a walk (Mathlib `SimpleGraph.Preconnected`)" },
      { phrase := phrase!"connected", prenominal := true, ty := GR, pred := close <| lamT GR (fun _ => tt) (k1 227),
        doc := "of a simple graph: nonempty and preconnected (Mathlib `SimpleGraph.Connected`)" },
      { phrase := phrase!"complete multipartite", prenominal := true, ty := GR, pred := close <| lamT GR (fun _ => tt) (k1 233),
        doc := "of a simple graph: non-adjacency is transitive (Mathlib `SimpleGraph.IsCompleteMultipartite`)" },
      { phrase := phrase!"bipartite with parts $v$ and $v$", prenominal := false, ty := GR,
        pred := close <| lamT SP (fun _ => tt) fun a => lamT SP (fun _ => tt) fun b => lamT GR (fun _ => tt) fun g => app2 (k1 234 g) a b,
        doc := "of a simple graph: the two sets are disjoint and every edge joins them (Mathlib `SimpleGraph.IsBipartiteWith`)" },
      { phrase := phrase!"embeddable in $v$", prenominal := false, ty := GR,
        pred := close <| lamT GR (fun _ => tt) fun g => lamT GR (fun _ => tt) fun h => k2 231 h g,
        doc := "of two simple graphs on the same type: the second contains a copy of the first (Mathlib `H ⊑ G`)" },
      { phrase := phrase!"$v$-free", prenominal := true, ty := GR,
        pred := close <| lamT GR (fun _ => tt) fun h => lamT GR (fun _ => tt) fun g => k2 232 h g,
        doc := "of a simple graph: it contains no copy of the other graph, on the same type (Mathlib `H.Free G`)" },
      { phrase := phrase!"monic", prenominal := true, ty := POL, pred := close <| lamT POL (fun _ => tt) (k1 192),
        doc := "of a polynomial: its leading coefficient is `1` (Mathlib `Polynomial.Monic`)" },
      { phrase := phrase!"separable", prenominal := true, ty := POL, pred := close <| lamT POL (fun _ => tt) (k1 197),
        doc := "of a polynomial over a commutative ring: coprime to its derivative (Mathlib `Polynomial.Separable`)" },
      { phrase := phrase!"squarefree", prenominal := true, ty := POL, pred := close <| lamT POL (fun _ => tt) (k1 198),
        doc := "of a polynomial: divisible by no square of a nonunit (Mathlib `Squarefree`)" },
      { phrase := phrase!"irreducible", prenominal := true, ty := POL, pred := close <| lamT POL (fun _ => tt) (k1 199),
        doc := "of a polynomial: not a unit, and not a product of two nonunits (Mathlib `Irreducible`)" },
      { phrase := phrase!"primitive", prenominal := true, ty := POL, pred := close <| lamT POL (fun _ => tt) (k1 211),
        doc := "of a polynomial over a commutative ring: the only common divisors of its coefficients are units (Mathlib `Polynomial.IsPrimitive`)" },
      { phrase := phrase!"monic of degree $v$", prenominal := false, ty := POL,
        pred := close <| lamT .real (fun _ => tt) fun n => lamT POL (fun _ => tt) fun f => k2 213 f n,
        doc := "of a polynomial: monic, with degree `n` (Mathlib `Polynomial.IsMonicOfDegree`)" },
      { phrase := phrase!"split", prenominal := true, ty := POL, pred := close <| lamT POL (fun _ => tt) (k1 200),
        doc := "of a polynomial over a field: a product of factors of degree one (Mathlib `Polynomial.Splits`)" },
      operationAdj phrase!"associative" (fun o => allT P fun x => allT P fun y => allT P fun z => eq (app2 o (app2 o x y) z) (app2 o x (app2 o y z)))
        "of a binary operation: `∀ x y z, (x ⋆ y) ⋆ z = x ⋆ (y ⋆ z)`",
      operationAdj phrase!"commutative" (fun o => allT P fun x => allT P fun y => eq (app2 o x y) (app2 o y x))
        "of a binary operation: `∀ x y, x ⋆ y = y ⋆ x`",
      operationAdj phrase!"idempotent" (fun o => allT P fun x => eq (app2 o x x) x)
        "of a binary operation: `∀ x, x ⋆ x = x`",
      relationAdj phrase!"reflexive" (fun r => allT P fun x => app2 r x x) "of a relation: `∀ x, R x x`",
      relationAdj phrase!"symmetric" (fun r => allT P fun x => allT P fun y => imp (app2 r x y) (app2 r y x)) "of a relation: `∀ x y, R x y → R y x`",
      relationAdj phrase!"transitive" (fun r => allT P fun x => allT P fun y => allT P fun z => imp (app2 r x y) (imp (app2 r y z) (app2 r x z)))
        "of a relation: `∀ x y z, R x y → R y z → R x z`",
      mapAdj phrase!"injective" (kk1 24) "of a map between two types (Mathlib `Function.Injective`)",
      mapAdj phrase!"one-to-one" (kk1 24) "(Mathlib `Function.Injective`)",
      mapAdj phrase!"surjective" (kk1 25) "(Mathlib `Function.Surjective`)",
      mapAdj phrase!"onto" (kk1 25) "(Mathlib `Function.Surjective`)",
      mapAdj phrase!"bijective" (kk1 26) "(Mathlib `Function.Bijective`)",
      mapAdj phrase!"continuous" (kk1 27) "of a map between topological spaces (Mathlib `Continuous`)",
      mapAdj phrase!"open" (kk1 28) "of a map: the image of every open set is open (Mathlib `IsOpenMap`)",
      mapAdj phrase!"closed" (kk1 29) "of a map: the image of every closed set is closed (Mathlib `IsClosedMap`)",
      mapAdj phrase!"uniformly continuous" (kk1 33) "of a map between metric spaces (Mathlib `UniformContinuous`)",
      mapAdj phrase!"monotone" (kk1 53) "of a map between ordered sets: `x ≤ y` implies `f x ≤ f y` (Mathlib `Monotone`)",
      mapAdj phrase!"strictly monotone" (kk1 54) "`x < y` implies `f x < f y` (Mathlib `StrictMono`)",
      mapAdj phrase!"strictly increasing" (kk1 54) "(Mathlib `StrictMono`)",
      mapAdj phrase!"antitone" (kk1 55) "`x ≤ y` implies `f y ≤ f x` (Mathlib `Antitone`)",
      mapAdj phrase!"linear" (kk1 56) "of a map between normed spaces over the real numbers (Mathlib `IsLinearMap ℝ`)",
      mapAdj phrase!"linear" (fun f => app (lift (.constAt 58 [P, Q, .par 2])) f)
        "of a map between two modules or vector spaces over the same ring or field `K` (Mathlib `IsLinearMap K`)",
      seqTo phrase!"convergent to $v$" "of a sequence in a topological space: `x_n → a` (Mathlib `Filter.Tendsto x atTop (nhds a)`)",
      seqTo phrase!"converging to $v$" "(Mathlib `Filter.Tendsto x atTop (nhds a)`)",
      seqAdj phrase!"convergent" true (fun x => exT P fun a => k2 69 x a) "converging to some point",
      seqAdj phrase!"Cauchy" true (k1 70) "of a sequence in a metric space (Mathlib `CauchySeq`)",
      seqAdj phrase!"bounded" true (k1 71) "of a sequence in a metric space: its terms lie in a ball (Mathlib `Bornology.IsBounded (Set.range x)`)",
      seqAdj phrase!"with a convergent subsequence" false (fun x => exT (.real ⟶ .real) fun p =>
          and (allR fun n => imp (isNat n) (isNat (app p n)))
            (and (allR fun n => imp (isNat n) (lt (app p n) (app p (add n (num 1)))))
              (exT P fun l => k2 69 (lamR fun n => app x (app p n)) l)))
        "`x_{φ(n)} → l` for some strictly increasing `φ : ℕ → ℕ` and some point `l`",
      { phrase := phrase!"normal", prenominal := false, ty := SP, pred := setP (k2 83 all),
        doc := "said of a subset of a group (`$H$ is normal`): a normal subgroup of the whole group (Mathlib `Subgroup.Normal`)" },
      { phrase := phrase!"normal in $v$", prenominal := false, ty := SP,
        pred := close <| lamT SP (fun _ => tt) fun a => lamT SP (fun _ => tt) fun h => k2 83 a h,
        doc := "of a subgroup: a normal subgroup of `K`" },
      { phrase := phrase!"of index $v$", prenominal := false, ty := SP,
        pred := close <| lamR fun n => lamT SP (fun _ => tt) fun h => eq (k2 87 all h) n,
        doc := "of a subgroup: its index in the whole group (Mathlib `Subgroup.index`)" },
      { phrase := phrase!"of finite index", prenominal := false, ty := SP,
        pred := close <| lamT SP (fun _ => tt) fun h => lt (num 0) (k2 87 all h),
        doc := "of a subgroup: finitely many cosets (Mathlib `Subgroup.FiniteIndex`)" },
      { phrase := phrase!"of order $v$", prenominal := false, ty := SP,
        pred := close <| lamR fun n => lamT SP (fun _ => tt) fun h => eq (k1 85 h) n,
        doc := "of a subgroup or a subset: it has `n` elements (Mathlib `Set.ncard`)" },
      { phrase := phrase!"of order $v$", prenominal := false, ty := P,
        pred := close <| lamR fun n => lamT P (fun _ => tt) fun x => eq (k1 86 x) n,
        doc := "of an element of a group or a monoid (Mathlib `orderOf`)" },
      { phrase := phrase!"of order at most $v$", prenominal := false, ty := P,
        pred := close <| lamR fun n => lamT P (fun _ => tt) fun x => and (lt (num 0) (k1 86 x)) (le (k1 86 x) n),
        doc := "of an element: of finite order `≤ n` (Mathlib `orderOf`)" },
      { phrase := phrase!"of order at most $v$", prenominal := false, ty := SP,
        pred := close <| lamR fun n => lamT SP (fun _ => tt) fun h => and (k1 101 h) (le (k1 85 h) n),
        doc := "of a subgroup or a subset: finite, with at most `n` elements" },
      { phrase := phrase!"of finite order", prenominal := false, ty := P,
        pred := close <| lamT P (fun _ => tt) fun x => lt (num 0) (k1 86 x),
        doc := "of an element: some positive power of it is `1` (Mathlib `IsOfFinOrder`)" },
      -- (said of a subset of a commutative ring: an ideal of the whole ring with the property)
      { phrase := phrase!"prime", prenominal := false, ty := SP, pred := setP (k2 91 all),
        doc := "said of a subset of a commutative ring (`$I$ is prime`): a prime ideal of the ring" },
      { phrase := phrase!"maximal", prenominal := false, ty := SP, pred := setP (k2 92 all),
        doc := "said of a subset of a commutative ring (`$I$ is maximal`): a maximal ideal of the ring" },
      preS phrase!"nonzero" (fun h => exT P fun x => and (app h x) (not (eq x (lift (.numAt 0 P)))))
        "of an ideal or a subset of a type with a zero: it has an element other than `0`",
      preS phrase!"trivial" (fun h => and (k1 82 h) (allT P fun x => imp (app h x) (eq x (lift (.numAt 1 P)))))
        "of a subgroup: its only element is `1`",
      preS phrase!"nontrivial" (fun h => and (k1 82 h) (exT P fun x => and (app h x) (not (eq x (lift (.numAt 1 P))))))
        "of a subgroup: it has an element other than `1`",
      preS phrase!"orthonormal" (k1 105) "of a subset of an inner product space (Mathlib `Orthonormal`)",
      preS phrase!"orthogonal" (fun h => allT P fun x => allT P fun y =>
          imp (and (and (app h x) (app h y)) (not (eq x y))) (eq (k2 42 x y) (num 0)))
        "of a subset of an inner product space: two different elements have inner product `0`",
      mapAdj phrase!"Lipschitz" (kk1 106) "of a map between metric spaces (Mathlib `LipschitzWith`, for some constant)",
      mapAdj phrase!"Lipschitz continuous" (kk1 106) "(Mathlib `LipschitzWith`)",
      { phrase := phrase!"of prime order", prenominal := false, ty := SP,
        pred := close <| lamT SP (fun _ => tt) fun h => Numbers.isPrime (k1 85 h), doc := "of a subgroup or a subset: a prime number of elements" },
      { phrase := phrase!"of prime order", prenominal := false, ty := P,
        pred := close <| lamT P (fun _ => tt) fun x => Numbers.isPrime (k1 86 x), doc := "of an element (Mathlib `orderOf`)" },
      preS phrase!"finite" (k1 101) "of a subset: it has finitely many elements (Mathlib `Set.Finite`)",
      preS phrase!"infinite" (fun h => not (k1 101 h)) "of a subset (Mathlib `Set.Infinite`)",
      preS phrase!"nonempty" (fun h => exT P fun x => app h x) "of a subset: it has an element (Mathlib `Set.Nonempty`)",
      preS phrase!"cyclic" (k1 100) "of a subgroup: one element generates it (Mathlib `Subgroup.zpowers`)",
      preS phrase!"abelian" (fun h => allT P fun a => allT P fun b => imp (and (app h a) (app h b)) (eq (k2 0 a b) (k2 0 b a)))
        "of a subgroup or a subset: its elements commute",
      elemAdj phrase!"nonzero" (fun x => not (eq x (lift (.numAt 0 P)))) "of an element of a type with a zero: `x ≠ 0`",
      elemAdj phrase!"invertible" (k1 95) "of an element of a monoid or a ring: it has an inverse (Mathlib `IsUnit`)",
      elemAdj phrase!"idempotent" (fun x => eq (k2 0 x x) x) "`x * x = x`",
      elemAdj phrase!"nilpotent" (k1 96) "of an element of a ring: some power of it is `0` (Mathlib `IsNilpotent`)",
      elemAdj phrase!"irreducible" (k1 97) "of an element: no unit, and a unit is a factor of each of its factorizations in two (Mathlib `Irreducible`)",
      elemAdj phrase!"prime" (k1 98) "of an element of a commutative ring (Mathlib `Prime`)",
      mapAdj phrase!"measurable" (kk1 78) "of a map between measurable spaces (Mathlib `Measurable`)",
      mapAdj phrase!"strongly measurable" (kk1 155) "of a map from a measurable space to a topological space: a limit of simple functions (Mathlib `MeasureTheory.StronglyMeasurable`)",
      preS phrase!"measurable" (k1 77) "of a subset of a measurable space (Mathlib `MeasurableSet`)",
      preS phrase!"linearly independent" (kk1 61) "of a subset of a module or vector space (Mathlib `LinearIndependent K` of its elements)",
      preS phrase!"bounded" (k1 181) "of a subset of a metric space: it lies in a ball (Mathlib `Bornology.IsBounded`)",
      preS phrase!"totally bounded" (k1 184) "of a subset of a metric space: finitely many balls of any radius cover it (Mathlib `TotallyBounded`)",
      preS phrase!"bounded above" (k1 51) "of a subset of an ordered set: it has an upper bound (Mathlib `BddAbove`)",
      preS phrase!"bounded below" (k1 52) "(Mathlib `BddBelow`)",
      preS phrase!"open" (k1 6) "in the topology that the type was bound with (Mathlib `IsOpen`)",
      preS phrase!"closed" (k1 7) "(Mathlib `IsClosed`)",
      preS phrase!"compact" (k1 8) "(Mathlib `IsCompact`)",
      preS phrase!"dense" (k1 9) "(Mathlib `Dense`)",
      preS phrase!"path-connected" (k1 129) "of a subset of a topological space (Mathlib `IsPathConnected`)",
      preS phrase!"path connected" (k1 129) "(Mathlib `IsPathConnected`)",
      preS [PItem.m [.id [71], .sym 95, .cmd w!"delta"]] (k1 130) "`$G_\\delta$`: a countable intersection of open sets (Mathlib `IsGδ`)",
      preS phrase!"meagre" (k1 131) "of a subset of a topological space: contained in a countable union of nowhere dense closed sets (Mathlib `IsMeagre`)",
      preS phrase!"meager" (k1 131) "(Mathlib `IsMeagre`)",
      preS phrase!"irreducible" (k1 132) "of a subset of a topological space (Mathlib `IsIrreducible`)",
      preS phrase!"convex" (k1 170) "of a subset of a real normed space: it contains the segment between any two of its points (Mathlib `Convex ℝ`)",
      preS phrase!"progression-free" (k1 158) "of a subset of an additive abelian group: `a + c = b + b` gives `a = b` for `a`, `b`, `c` in it (Mathlib `ThreeAPFree`)",
      preS phrase!"three-term progression-free" (k1 158) "(Mathlib `ThreeAPFree`)",
      preS phrase!"subsingleton" (k1 167) "of a subset: any two of its elements are equal (Mathlib `Set.Subsingleton`)",
      { phrase := phrase!"associated to $v$", prenominal := false, ty := P,
        pred := close <| lamT P (fun _ => tt) fun b => lamT P (fun _ => tt) fun a => k2 166 a b,
        doc := "of two elements of a monoid: one is the other times a unit (Mathlib `Associated`)" },
      preS phrase!"directed" (k1 148) "of a subset of an ordered set: every two elements have an upper bound in it (Mathlib `DirectedOn (· ≤ ·)`)",
      preS phrase!"totally disconnected" (k1 133) "of a subset of a topological space (Mathlib `IsTotallyDisconnected`)",
      elemAdj phrase!"self-adjoint" (k1 135) "of an element of a ring with a star: `a* = a` (Mathlib `IsSelfAdjoint`)",
      elemAdj phrase!"normal" (k1 136) "of an element of a ring with a star: `a* a = a a*` (Mathlib `IsStarNormal`)",
      { phrase := phrase!"covered by $v$", prenominal := false, ty := P,
        pred := close <| lamT P (fun _ => tt) fun b => lamT P (fun _ => tt) fun a => k2 271 a b,
        doc := "of two elements of an ordered set: `a < b` with nothing strictly between (Mathlib `a ⋖ b`)" },
      { phrase := phrase!"weakly covered by $v$", prenominal := false, ty := P,
        pred := close <| lamT P (fun _ => tt) fun b => lamT P (fun _ => tt) fun a => k2 272 a b,
        doc := "of two elements of a preordered set: `a ≤ b` with nothing strictly between (Mathlib `a ⩿ b`)" },
      { phrase := phrase!"relatively prime to $v$", prenominal := false, ty := P,
        pred := close <| lamT P (fun _ => tt) fun b => lamT P (fun _ => tt) fun a => k2 280 a b,
        doc := "of two elements of a monoid: every common divisor is a unit (Mathlib `IsRelPrime`)" },
      { phrase := phrase!"codisjoint from $v$", prenominal := false, ty := P,
        pred := close <| lamT P (fun _ => tt) fun b => lamT P (fun _ => tt) fun a => k2 281 a b,
        doc := "of two elements of an ordered set with a greatest element: only the greatest is above both (Mathlib `Codisjoint`)" },
      { phrase := phrase!"topologically indistinguishable from $v$", prenominal := false, ty := P,
        pred := close <| lamT P (fun _ => tt) fun b => lamT P (fun _ => tt) fun a => k2 283 a b,
        doc := "of two points of a topological space: they have the same neighbourhoods (Mathlib `Inseparable`)" },
      elemAdj phrase!"regular" (k1 279) "of an element of a set with a multiplication: multiplication by it on either side is injective (Mathlib `IsRegular`)",
      mapAdj phrase!"uniformly inducing" (kk1 286) "of a map between uniform spaces (Mathlib `IsUniformInducing`)",
      { phrase := phrase!"with dense range", prenominal := false, ty := PQ, pred := mapP (kk1 285),
        doc := "of a map to a topological space: its range is dense (Mathlib `DenseRange`)" },
      elemAdj phrase!"maximal" (k1 144) "of an element of an ordered set: nothing is above it unless equal (Mathlib `IsMax`)",
      elemAdj phrase!"minimal" (k1 145) "of an element of an ordered set: nothing is below it unless equal (Mathlib `IsMin`)",
      { phrase := phrase!"injective on $v$", prenominal := false, ty := PQ,
        pred := close <| lamT SP (fun _ => tt) fun a => lamT PQ (fun _ => tt) fun f => kk2 152 f a,
        doc := "of a map and a set of its domain: injective on the set (Mathlib `Set.InjOn`)" },
      { phrase := phrase!"surjective from $v$ onto $v$", prenominal := false, ty := PQ,
        pred := close <| lamT SP (fun _ => tt) fun a => lamT SQ (fun _ => tt) fun b => lamT PQ (fun _ => tt) fun f => app (kk2 153 f a) b,
        doc := "of a map: the second set lies in the image of the first (Mathlib `Set.SurjOn`)" },
      { phrase := phrase!"bijective from $v$ onto $v$", prenominal := false, ty := PQ,
        pred := close <| lamT SP (fun _ => tt) fun a => lamT SQ (fun _ => tt) fun b => lamT PQ (fun _ => tt) fun f => app (kk2 154 f a) b,
        doc := "of a map: it maps the first set bijectively onto the second (Mathlib `Set.BijOn`)" },
      mapAdj phrase!"inducing" (kk1 149) "of a map between topological spaces (Mathlib `Topology.IsInducing`)",
      mapAdj phrase!"proper" (kk1 140) "of a map between topological spaces (Mathlib `IsProperMap`)",
      preIn phrase!"$v$-open" (k2 12) "open in the topology `τ` that the article names (Mathlib `IsOpen[τ]`)",
      preIn phrase!"$v$-closed" (k2 13) "(Mathlib `IsClosed[τ]`)",
      preIn phrase!"$v$-compact" (k2 14) "(Mathlib `@IsCompact _ τ`)",
      preIn phrase!"$v$-dense" (k2 15) "(Mathlib `@Dense _ τ`)",
      postIn phrase!"open in $v$" (k2 12) "(Mathlib `IsOpen[τ]`)",
      postIn phrase!"closed in $v$" (k2 13) "(Mathlib `IsClosed[τ]`)",
      postIn phrase!"compact in $v$" (k2 14) "(Mathlib `@IsCompact _ τ`)",
      postIn phrase!"dense in $v$" (k2 15) "(Mathlib `@Dense _ τ`)",
      cmpT phrase!"finer than $v$" (k2 18) "every `σ`-open set is `τ`-open (Mathlib `τ ≤ σ`)",
      cmpT phrase!"coarser than $v$" (fun τ σ => k2 18 σ τ) "every `τ`-open set is `σ`-open (Mathlib `σ ≤ τ`)",
      adjT phrase!"hausdorff" (k1 19) "(Mathlib `@T2Space _ τ`)",
      adjT phrase!"compact" (k1 20) "(Mathlib `@CompactSpace _ τ`)",
      adjT phrase!"connected" (k1 21) "(Mathlib `@ConnectedSpace _ τ`)",
      adjT phrase!"discrete" (k1 22) "(Mathlib `@DiscreteTopology _ τ`)"] ++ Segments.mods
    notions := [
      { name := phrase!"floor of $v$", ty := P ⟶ .real, value := .constAt 268 [P],
        doc := "of an element of a floor ring: the greatest integer at most it (Mathlib `⌊x⌋`)" },
      { name := phrase!"ceiling of $v$", ty := P ⟶ .real, value := .constAt 269 [P],
        doc := "of an element of a floor ring: the least integer at least it (Mathlib `⌈x⌉`)" },
      { name := phrase!"fractional part of $v$", ty := P ⟶ P, value := .constAt 270 [P],
        doc := "of an element of a floor ring: the element minus its floor (Mathlib `Int.fract`)" },
      { name := phrase!"least element of $v$", ty := SP ⟶ P, value := close <| lamT SP (fun _ => tt) fun _ => k 259,
        doc := "of an ordered set with one (Mathlib `⊥`)" },
      { name := phrase!"greatest element of $v$", ty := SP ⟶ P, value := close <| lamT SP (fun _ => tt) fun _ => k 260,
        doc := "of an ordered set with one (Mathlib `⊤`)" },
      { name := phrase!"adjacency matrix of $v$ over $v$", ty := cls 181 Q ⟶ SP ⟶ MAT,
        value := close <| lamT (cls 181 Q) (fun _ => tt) fun g => lamT SP (fun _ => tt) fun _ => app (lift (.constAt 267 [P, Q])) g,
        doc := "of a simple graph on a finite index set, over a ring: the square matrix with `1` in row `i` and column `j` where `i` and `j` are adjacent, and `0` elsewhere (Mathlib `SimpleGraph.adjMatrix`)" },
      { name := phrase!"determinant of $v$", ty := MAT ⟶ P, value := .constAt 238 [P, Q],
        doc := "of a square matrix over a commutative ring (Mathlib `Matrix.det`)" },
      { name := phrase!"trace of $v$", ty := MAT ⟶ P, value := .constAt 239 [P, Q],
        doc := "of a square matrix: the sum of its diagonal entries (Mathlib `Matrix.trace`)" },
      { name := phrase!"transpose of $v$", ty := MAT ⟶ MAT, value := .constAt 240 [P, Q],
        doc := "of a square matrix (Mathlib `Matrix.transpose`)" },
      { name := phrase!"conjugate transpose of $v$", ty := MAT ⟶ MAT, value := .constAt 247 [P, Q],
        doc := "of a square matrix over a star ring (Mathlib `Matrix.conjTranspose`)" },
      { name := phrase!"entry of $v$ in row $v$ and column $v$", ty := MAT ⟶ Q ⟶ Q ⟶ P, value := .constAt 243 [P, Q],
        doc := "of a square matrix (Mathlib `A i j`)" },
      { name := phrase!"diagonal entry of $v$ at $v$", ty := MAT ⟶ Q ⟶ P, value := .constAt 245 [P, Q],
        doc := "of a square matrix (Mathlib `Matrix.diag A i`)" },
      { name := phrase!"single-entry matrix with $v$ in row $v$ and column $v$", ty := P ⟶ Q ⟶ Q ⟶ MAT, value := .constAt 256 [P, Q],
        doc := "the square matrix with one entry in a given place and `0` elsewhere (Mathlib `Matrix.single i j a`)" },
      { name := phrase!"adjugate of $v$", ty := MAT ⟶ MAT, value := .constAt 257 [P, Q],
        doc := "of a square matrix over a commutative ring: the transpose of its matrix of cofactors (Mathlib `Matrix.adjugate`)" },
      { name := phrase!"characteristic polynomial of $v$", ty := MAT ⟶ POL, value := .constAt 258 [P, Q],
        doc := "of a square matrix over a commutative ring: `det(xI - A)` (Mathlib `Matrix.charpoly`)" },
      { name := phrase!"Hadamard product of $v$ and $v$", ty := MAT ⟶ MAT ⟶ MAT, value := .constAt 246 [P, Q],
        doc := "of two square matrices: their entrywise product (Mathlib `Matrix.hadamard`)" },
      { name := phrase!"identity matrix over $v$ indexed by $v$", ty := SP ⟶ SQ ⟶ MAT,
        value := close <| lamT SP (fun _ => tt) fun _ => lamT SQ (fun _ => tt) fun _ => lift (.constAt 250 [P, Q]),
        doc := "(Mathlib `(1 : Matrix I I R)`)" },
      { name := phrase!"complete graph on $v$", ty := SP ⟶ GR, value := close <| lamT SP (fun _ => tt) fun _ => k 228,
        doc := "on a type: every two distinct vertices are adjacent (Mathlib `completeGraph V`, `⊤`)" },
      { name := phrase!"star graph centred at $v$", ty := P ⟶ GR, value := .constAt 235 [P],
        doc := "the graph whose edges join the centre to every other vertex (Mathlib `SimpleGraph.starGraph`)" },
      { name := phrase!"set of neighbours of $v$ in $v$", ty := P ⟶ GR ⟶ SP,
        value := close <| lamT P (fun _ => tt) fun v => lamT GR (fun _ => tt) fun g => k2 230 g v,
        doc := "of a vertex of a simple graph (Mathlib `G.neighborSet v`)" },
      { name := phrase!"set of common neighbours of $v$ and $v$ in $v$", ty := P ⟶ P ⟶ GR ⟶ SP,
        value := close <| lamT P (fun _ => tt) fun v => lamT P (fun _ => tt) fun w => lamT GR (fun _ => tt) fun g => app (k2 229 g v) w,
        doc := "of two vertices of a simple graph (Mathlib `G.commonNeighbors v w`)" },
      { name := phrase!"trailing degree of $v$", ty := POL ⟶ .real, value := .constAt 206 [P],
        doc := "of a polynomial: the lowest power with a nonzero coefficient (Mathlib `Polynomial.natTrailingDegree`)" },
      { name := phrase!"reverse of $v$", ty := POL ⟶ POL, value := .constAt 207 [P],
        doc := "of a polynomial: its coefficients in the opposite order, up to its degree (Mathlib `Polynomial.reverse`)" },
      { name := phrase!"mirror of $v$", ty := POL ⟶ POL, value := .constAt 208 [P],
        doc := "of a polynomial: its coefficients in the opposite order, keeping the trailing degree (Mathlib `Polynomial.mirror`)" },
      { name := phrase!"remainder of $v$ on division by $v$", ty := POL ⟶ POL ⟶ POL, value := .constAt 209 [P],
        doc := "of a polynomial by a monic one (Mathlib `Polynomial.modByMonic`, `f %ₘ g`)" },
      { name := phrase!"quotient of $v$ on division by $v$", ty := POL ⟶ POL ⟶ POL, value := .constAt 210 [P],
        doc := "of a polynomial by a monic one (Mathlib `Polynomial.divByMonic`, `f /ₘ g`)" },
      { name := phrase!"next coefficient of $v$", ty := POL ⟶ P, value := .constAt 212 [P],
        doc := "of a polynomial: the coefficient below the leading one (Mathlib `Polynomial.nextCoeff`)" },
      { name := phrase!"separable degree of $v$", ty := POL ⟶ .real, value := .constAt 214 [P],
        doc := "of a polynomial over a field: the number of its distinct roots in an algebraic closure (Mathlib `Polynomial.natSepDegree`)" },
      { name := phrase!"$v$th cyclotomic polynomial over $v$", ty := .real ⟶ SP ⟶ POL,
        value := close <| lamT .real (fun _ => tt) fun n => lamT SP (fun _ => tt) fun _ => k1 215 n,
        doc := "over a ring (Mathlib `Polynomial.cyclotomic n R`)" },
      { name := phrase!"$v$th rising factorial polynomial over $v$", ty := .real ⟶ SP ⟶ POL,
        value := close <| lamT .real (fun _ => tt) fun n => lamT SP (fun _ => tt) fun _ => k1 216 n,
        doc := "`x(x+1)⋯(x+n-1)` over a ring (Mathlib `ascPochhammer R n`)" },
      { name := phrase!"$v$th falling factorial polynomial over $v$", ty := .real ⟶ SP ⟶ POL,
        value := close <| lamT .real (fun _ => tt) fun n => lamT SP (fun _ => tt) fun _ => k1 217 n,
        doc := "`x(x-1)⋯(x-n+1)` over a ring (Mathlib `descPochhammer R n`)" },
      { name := phrase!"minimal polynomial of $v$ over $v$", ty := P ⟶ SQ ⟶ cls 180 Q,
        value := close <| lamT P (fun _ => tt) fun a => lamT SQ (fun _ => tt) fun _ => app (lift (.constAt 218 [P, Q])) a,
        doc := "of an element of an algebra over a commutative ring: the monic polynomial of least degree with the element as a root, `0` where there is none (Mathlib `minpoly`)" },
      { name := phrase!"derivative of $v$", ty := POL ⟶ POL, value := .constAt 220 [P],
        doc := "of a polynomial: the formal derivative (Mathlib `Polynomial.derivative`)" },
      { name := phrase!"$v$th coefficient of $v$", ty := .real ⟶ POL ⟶ P, value := .constAt 221 [P],
        doc := "of a polynomial: its coefficient of `x^n` (Mathlib `Polynomial.coeff f n`)" },
      { name := phrase!"leading coefficient of $v$", ty := POL ⟶ P, value := .constAt 193 [P],
        doc := "of a polynomial: its coefficient of the highest power (Mathlib `Polynomial.leadingCoeff`)" },
      { name := phrase!"degree of $v$", ty := POL ⟶ .real, value := .constAt 194 [P],
        doc := "of a polynomial: the highest power with a nonzero coefficient, `0` for the zero polynomial (Mathlib `Polynomial.natDegree`)" },
      { name := phrase!"value of $v$ at $v$", ty := POL ⟶ P ⟶ P, value := .constAt 195 [P],
        doc := "of a polynomial at an element of its ring (Mathlib `Polynomial.eval`)" },
      { name := phrase!"composition of $v$ and $v$", ty := POL ⟶ POL ⟶ POL, value := .constAt 196 [P],
        doc := "of two polynomials: the first with the second in place of the variable (Mathlib `Polynomial.comp`)" },
      { name := phrase!"open thickening of $v$ of radius $v$", ty := SP ⟶ .real ⟶ SP,
        value := close <| lamT SP (fun _ => tt) fun a => lamT .real (fun _ => tt) fun r => k2 288 r a,
        doc := "of a subset of a (pseudo)metric space: the points at distance less than the radius from it (Mathlib `Metric.thickening`)" },
      { name := phrase!"closed thickening of $v$ of radius $v$", ty := SP ⟶ .real ⟶ SP,
        value := close <| lamT SP (fun _ => tt) fun a => lamT .real (fun _ => tt) fun r => k2 289 r a,
        doc := "of a subset of a (pseudo)metric space: the points at distance at most the radius from it (Mathlib `Metric.cthickening`)" },
      { name := phrase!"open ball of radius $v$ around $v$", ty := .real ⟶ P ⟶ SP,
        value := close <| lamT .real (fun _ => tt) fun r => lamT P (fun _ => tt) fun x => k2 182 x r,
        doc := "in a metric space (Mathlib `Metric.ball`, as a set)" },
      { name := phrase!"open ball of radius $v$ centered at $v$", ty := .real ⟶ P ⟶ SP,
        value := close <| lamT .real (fun _ => tt) fun r => lamT P (fun _ => tt) fun x => k2 182 x r,
        doc := "in a metric space (Mathlib `Metric.ball`, as a set)" },
      { name := phrase!"open ball of radius $v$ centred at $v$", ty := .real ⟶ P ⟶ SP,
        value := close <| lamT .real (fun _ => tt) fun r => lamT P (fun _ => tt) fun x => k2 182 x r,
        doc := "in a metric space (Mathlib `Metric.ball`, as a set)" },
      { name := phrase!"closed ball of radius $v$ around $v$", ty := .real ⟶ P ⟶ SP,
        value := close <| lamT .real (fun _ => tt) fun r => lamT P (fun _ => tt) fun x => k2 183 x r,
        doc := "in a metric space (Mathlib `Metric.closedBall`, as a set)" },
      { name := phrase!"closed ball of radius $v$ centered at $v$", ty := .real ⟶ P ⟶ SP,
        value := close <| lamT .real (fun _ => tt) fun r => lamT P (fun _ => tt) fun x => k2 183 x r,
        doc := "in a metric space (Mathlib `Metric.closedBall`, as a set)" },
      { name := phrase!"closed ball of radius $v$ centred at $v$", ty := .real ⟶ P ⟶ SP,
        value := close <| lamT .real (fun _ => tt) fun r => lamT P (fun _ => tt) fun x => k2 183 x r,
        doc := "in a metric space (Mathlib `Metric.closedBall`, as a set)" },
      { name := phrase!"set of inverses of $v$", ty := SP ⟶ SP, value := .constAt 186 [P],
        doc := "of a subset of a group: `U⁻¹` (Mathlib `Set.inv`)" },
      { name := phrase!"orbit of $v$", ty := P ⟶ SP, value := .constAt 188 [P, Q],
        doc := "of an element of a set with an action of a group: the elements that the group moves it to (Mathlib `MulAction.orbit G x`)" },
      { name := phrase!"stabilizer of $v$", ty := P ⟶ SQ, value := .constAt 189 [P, Q],
        doc := "of an element of a set with an action of a group: the group elements that fix it, as a set (Mathlib `MulAction.stabilizer G x`)" },
      { name := phrase!"translate by $v$ of $v$", ty := Q ⟶ P ⟶ P, value := .constAt 190 [P, Q],
        doc := "of a point of an affine space by a vector (Mathlib `v +ᵥ p`)" },
      { name := phrase!"vector difference of $v$ and $v$", ty := P ⟶ P ⟶ Q, value := .constAt 191 [P, Q],
        doc := "of two points of an affine space: the vector that leads from the second to the first (Mathlib `p -ᵥ q`)" },
      { name := phrase!"boundary of $v$", ty := SP ⟶ SP, value := .constAt 173 [P], doc := "of a subset of a topological space: the closure without the interior (Mathlib `frontier`)" },
      { name := phrase!"frontier of $v$", ty := SP ⟶ SP, value := .constAt 173 [P], doc := "(Mathlib `frontier`)" },
      { name := phrase!"diameter of $v$", ty := SP ⟶ .real, value := .constAt 174 [P], doc := "of a subset of a metric space: the supremum of the distances (Mathlib `Metric.diam`; `0` for an unbounded set)" },
      { name := phrase!"centralizer of $v$", ty := P ⟶ SP, value := .constAt 175 [P], doc := "of an element of a group: the elements that commute with it (Mathlib `Subgroup.centralizer`, as a set)" },
      { name := phrase!"closure of $v$", ty := SP ⟶ SP, value := .constAt 10 [P], doc := "(Mathlib `closure`)" },
      { name := phrase!"interior of $v$", ty := SP ⟶ SP, value := .constAt 11 [P], doc := "(Mathlib `interior`)" },
      { name := phrase!"closure of $v$ in $v$", ty := SP ⟶ TOP ⟶ SP, doc := "in a topology that the article names (Mathlib `@closure _ τ`)",
        value := close <| lamT SP (fun _ => tt) fun a => lamT TOP (fun _ => tt) fun τ => k2 16 τ a },
      { name := phrase!"interior of $v$ in $v$", ty := SP ⟶ TOP ⟶ SP, doc := "(Mathlib `@interior _ τ`)",
        value := close <| lamT SP (fun _ => tt) fun a => lamT TOP (fun _ => tt) fun τ => k2 17 τ a },
      { name := phrase!"image of $v$ under $v$", ty := SP ⟶ PQ ⟶ SQ, doc := "of a set under a map, also `f(A)` (Mathlib `f '' A`)",
        value := close <| lamT SP (fun _ => tt) fun a => lamT PQ (fun _ => tt) fun f => kk2 34 f a },
      { name := phrase!"preimage of $v$ under $v$", ty := SQ ⟶ PQ ⟶ SP, doc := "also `f^{-1}(B)` (Mathlib `f ⁻¹' B`)",
        value := close <| lamT SQ (fun _ => tt) fun b => lamT PQ (fun _ => tt) fun f => kk2 35 f b },
      { name := phrase!"inverse image of $v$ under $v$", ty := SQ ⟶ PQ ⟶ SP, doc := "(Mathlib `f ⁻¹' B`)",
        value := close <| lamT SQ (fun _ => tt) fun b => lamT PQ (fun _ => tt) fun f => kk2 35 f b },
      { name := phrase!"image of $v$", ty := PQ ⟶ SQ, value := .constAt 36 [P, Q], doc := "of a map: the set of its values (Mathlib `Set.range`)" },
      { name := phrase!"range of $v$", ty := PQ ⟶ SQ, value := .constAt 36 [P, Q], doc := "(Mathlib `Set.range`)" },
      { name := phrase!"kernel of $v$", ty := PQ ⟶ SP, doms := [some (mapP (kk1 38))],
        doc := "of a homomorphism of groups: the set of the elements that it sends to `1`",
        value := close <| lamT PQ (fun _ => tt) fun f => lamT P (fun _ => tt) fun x => eq (app f x) (lift (.numAt 1 Q)) },
      { name := phrase!"kernel of $v$", ty := PQ ⟶ SP,
        doms := [some (mapP fun f => app (lift (.constAt 58 [P, Q, .par 2])) f)],
        doc := "of a linear map between two modules or vector spaces: the set of the elements that it sends to `0`",
        value := close <| lamT PQ (fun _ => tt) fun f => lamT P (fun _ => tt) fun x => eq (app f x) (lift (.numAt 0 Q)) },
      { name := phrase!"characteristic of $v$", ty := SP ⟶ .real, doms := [some (setP (k1 94))], value := .constAt 108 [P],
        doc := "of a ring or a field, or of a subring: also `\\operatorname{char}(K)` (Mathlib `ringChar`)" },
      { name := phrase!"identity of $v$", ty := SP ⟶ P, doc := "of a group or a monoid: its `1`",
        value := close <| lamT SP (fun _ => tt) fun _ => lift (.numAt 1 P) },
      { name := phrase!"identity element of $v$", ty := SP ⟶ P, doc := "its `1`",
        value := close <| lamT SP (fun _ => tt) fun _ => lift (.numAt 1 P) },
      { name := phrase!"neutral element of $v$", ty := SP ⟶ P, doc := "its `1`",
        value := close <| lamT SP (fun _ => tt) fun _ => lift (.numAt 1 P) },
      { name := phrase!"order of $v$", ty := SP ⟶ .real, value := .constAt 85 [P],
        doc := "of a group or of a subset: the number of its elements, `0` where it is infinite (Mathlib `Nat.card`, `Set.ncard`)" },
      { name := phrase!"cardinality of $v$", ty := SP ⟶ .real, value := .constAt 85 [P], doc := "(Mathlib `Set.ncard`)" },
      { name := phrase!"number of elements of $v$", ty := SP ⟶ .real, value := .constAt 85 [P], doc := "(Mathlib `Set.ncard`)" },
      { name := phrase!"order of $v$", ty := P ⟶ .real, value := .constAt 86 [P],
        doc := "of an element of a group or a monoid: the least `n > 0` with `gⁿ = 1`, `0` where there is none (Mathlib `orderOf`)" },
      { name := phrase!"center of $v$", ty := SP ⟶ SP, value := .constAt 84 [P],
        doc := "of a group or of a subgroup: its elements that commute with all its elements (Mathlib `Subgroup.center`, as a set)" },
      { name := phrase!"centre of $v$", ty := SP ⟶ SP, value := .constAt 84 [P], doc := "as `center of`" },
      { name := phrase!"index of $v$ in $v$", ty := SP ⟶ SP ⟶ .real, doms := [some (setP (k1 82)), some (setP (k1 82))],
        doc := "of a subgroup in a group or in a subgroup, also `[G:H]`: `0` where it is infinite (Mathlib `Subgroup.index`, `Subgroup.relIndex`)",
        value := close <| lamT SP (fun _ => tt) fun h => lamT SP (fun _ => tt) fun g => k2 87 g h },
      { name := phrase!"complement of $v$", ty := SP ⟶ SP, value := .constAt 176 [P], doc := "of a subset of the type: the elements outside it (Mathlib `Aᶜ`)" },
      { name := phrase!"normalizer of $v$", ty := SP ⟶ SP, value := .constAt 177 [P],
        doc := "of a subset of a group: the elements `g` with `h ∈ H ↔ g h g⁻¹ ∈ H` for all `h` (Mathlib `Subgroup.normalizer` for a subgroup)" },
      { name := phrase!"conjugacy class of $v$", ty := P ⟶ SP, value := .constAt 178 [P],
        doc := "of an element of a group: the elements conjugate to it (Mathlib `IsConj`)" },
      { name := phrase!"subgroup generated by $v$", ty := P ⟶ SP, value := .constAt 179 [P],
        doc := "by an element of a group: its powers (Mathlib `Subgroup.zpowers`, as a set)" },
      { name := phrase!"ideal generated by $v$", ty := P ⟶ SP, value := .constAt 180 [P],
        doc := "by an element of a commutative ring: its multiples (Mathlib `Ideal.span {a}`, as a set)" },
      { name := phrase!"subgroup generated by $v$", ty := SP ⟶ SP, value := .constAt 88 [P],
        doc := "by a subset of a group (Mathlib `Subgroup.closure`, as a set)" },
      { name := phrase!"ideal generated by $v$", ty := SP ⟶ SP, value := .constAt 93 [P],
        doc := "by a subset of a commutative ring (Mathlib `Ideal.span`, as a set)" },
      { name := phrase!"radical of $v$", ty := SP ⟶ SP, value := .constAt 159 [P],
        doc := "of a subset of a commutative ring: the elements with a power in the ideal it generates (Mathlib `Ideal.radical`, as a set)" },
      { name := phrase!"Jacobson radical of $v$", ty := SP ⟶ SP, value := .constAt 160 [P],
        doc := "of a subset of a commutative ring: the intersection of the maximal ideals above the ideal it generates (Mathlib `Ideal.jacobson`, as a set)" },
      { name := phrase!"sum of the ideals $v$ and $v$", ty := SP ⟶ SP ⟶ SP, value := .constAt 161 [P],
        doc := "of two subsets of a commutative ring: the sum of the ideals they generate (Mathlib `I ⊔ J`, as a set)" },
      { name := phrase!"product of the ideals $v$ and $v$", ty := SP ⟶ SP ⟶ SP, value := .constAt 162 [P],
        doc := "of two subsets of a commutative ring: the product of the ideals they generate (Mathlib `I * J`, as a set)" },
      { name := phrase!"convex hull of $v$", ty := SP ⟶ SP, value := .constAt 172 [P],
        doc := "of a subset of a real normed space: the least convex set containing it (Mathlib `convexHull ℝ`)" },
      { name := phrase!"set of extreme points of $v$", ty := SP ⟶ SP, value := .constAt 171 [P],
        doc := "of a subset of a real normed space (Mathlib `Set.extremePoints ℝ`)" },
      { name := phrase!"orthogonal complement of $v$", ty := SP ⟶ SP, value := .constAt 163 [P],
        doc := "of a subset of a real inner product space: the vectors orthogonal to all of it (Mathlib `Kᗮ` of its span)" },
      { name := phrase!"closed interval from $v$ to $v$", ty := P ⟶ P ⟶ SP, value := .constAt 164 [P],
        doc := "in a preordered set: the elements between the two, ends included (Mathlib `Set.Icc`)" },
      { name := phrase!"open interval from $v$ to $v$", ty := P ⟶ P ⟶ SP, value := .constAt 165 [P],
        doc := "in a preordered set: the elements strictly between the two (Mathlib `Set.Ioo`)" },
      { name := phrase!"symmetric difference of $v$ and $v$", ty := SP ⟶ SP ⟶ SP, value := .constAt 168 [P],
        doc := "of two subsets: the elements of exactly one of them (Mathlib `symmDiff`)" },
      { name := phrase!"commutator of $v$ and $v$", ty := P ⟶ P ⟶ P, value := .constAt 89 [P],
        doc := "of two elements of a group, also `[g,h]`: `g h g⁻¹ h⁻¹` (Mathlib `⁅g, h⁆`)" },
      { name := phrase!"join of $v$ and $v$", ty := P ⟶ P ⟶ P, value := .constAt 79 [P], doc := "of two elements of a lattice: their least upper bound (Mathlib `a ⊔ b`)" },
      { name := phrase!"meet of $v$ and $v$", ty := P ⟶ P ⟶ P, value := .constAt 80 [P], doc := "their greatest lower bound (Mathlib `a ⊓ b`)" },
      { name := phrase!"span of $v$", ty := SP ⟶ SP, value := .constAt 60 [P, Q],
        doc := "of a subset of a module or vector space (Mathlib `Submodule.span K s`, as a set)" },
      { name := phrase!"linear span of $v$", ty := SP ⟶ SP, value := .constAt 60 [P, Q], doc := "(Mathlib `Submodule.span K s`)" },
      { name := phrase!"successor of $v$", ty := P ⟶ P, value := .constAt 156 [P],
        doc := "in an order with successors: the least element above, or itself where there is none (Mathlib `Order.succ`)" },
      { name := phrase!"predecessor of $v$", ty := P ⟶ P, value := .constAt 157 [P],
        doc := "in an order with predecessors: the greatest element below, or itself where there is none (Mathlib `Order.pred`)" },
      { name := phrase!"connected component of $v$", ty := P ⟶ SP, value := .constAt 134 [P],
        doc := "of a point of a topological space: the largest connected set that contains it (Mathlib `connectedComponent`)" },
      { name := phrase!"support of $v$", ty := (P ⟶ .real) ⟶ SP, value := .constAt 151 [P],
        doc := "of a real function: the points where it is not zero (Mathlib `Function.support`)" },
      { name := phrase!"greatest common divisor of $v$ and $v$", ty := P ⟶ P ⟶ P, value := .constAt 142 [P],
        doc := "of two elements of a GCD monoid (Mathlib `gcd`)" },
      { name := phrase!"least common multiple of $v$ and $v$", ty := P ⟶ P ⟶ P, value := .constAt 143 [P],
        doc := "of two elements of a GCD monoid (Mathlib `lcm`)" },
      { name := phrase!"dimension of $v$", ty := SP ⟶ .real, value := .constAt 63 [P, Q],
        doc := "of a vector space or of a subset of one: the dimension of its span, `0` where that is infinite (Mathlib `Module.finrank K`)" }] ++ Segments.notions
    methods := [
      { ty := P, op := .fn w!"@norm", const := 40, doc := "`\\lVert x\\rVert`, `\\|x\\|`: the norm of a normed space (Mathlib `‖x‖`)" },
      { ty := P, op := .fn w!"@smul", const := 41, doc := "`cx`, `c\\cdot x` for a real number `c` and an element of a normed space (Mathlib `c • x`)" },
      { ty := P, op := .fn w!"@smul", const := 187, doc := "`g\\cdot x` for an element `g` of a group and an element `x` of a set with an action of it (Mathlib `g • x`)" },
      { ty := P, op := .fn w!"@smul", const := 57, doc := "`cv`, `c\\cdot v` for a scalar `c` and an element of a module or vector space over the ring or field of the scalars (Mathlib `c • v`)" },
      { ty := P, op := .fn w!"@inner", const := 42, doc := "`\\langle x,y\\rangle`: the inner product of an inner product space (Mathlib `inner ℝ x y`)" },
      { ty := P, op := .fn w!"\\sqcup", const := 79, doc := "`a\\vee b`, `a\\sqcup b` of two elements of a lattice: their join (Mathlib `a ⊔ b`)" },
      { ty := P, op := .fn w!"\\sqcap", const := 80, doc := "`a\\wedge b`, `a\\sqcap b` of two elements of a lattice: their meet (Mathlib `a ⊓ b`)" },
      { ty := P, op := .decor w!"^*", const := 81, doc := "`a^*`, `a^{*}`, `a^\\ast` of an element of a ring with a star, such as a C*-algebra (Mathlib `star a`)" },
      { ty := P, op := .fn w!"@Icc", const := 164, doc := "`[a,b]` of two elements of a preordered set: the elements between them, ends included (Mathlib `Set.Icc`)" },
      { ty := P, op := .fn w!"@Ioo", const := 165, doc := "`x\\in(a,b)` in a preordered set: strictly between the two (Mathlib `Set.Ioo`)" },
      { ty := P, op := .fn w!"@Ioc", const := 261, doc := "`(a,b]` in a preordered set (Mathlib `Set.Ioc`)" },
      { ty := P, op := .fn w!"@Ico", const := 262, doc := "`[a,b)` in a preordered set (Mathlib `Set.Ico`)" },
      { ty := P, op := .fn w!"@Ici", const := 263, doc := "`[a,\\infty)` in a preordered set: the elements at least `a` (Mathlib `Set.Ici`)" },
      { ty := P, op := .fn w!"@Ioi", const := 264, doc := "`(a,\\infty)` in a preordered set: the elements greater than `a` (Mathlib `Set.Ioi`)" },
      { ty := P, op := .fn w!"@Iic", const := 265, doc := "`(-\\infty,b]` in a preordered set: the elements at most `b` (Mathlib `Set.Iic`)" },
      { ty := P, op := .fn w!"@Iio", const := 266, doc := "`(-\\infty,b)` in a preordered set: the elements less than `b` (Mathlib `Set.Iio`)" },
      { ty := P, op := .fn w!"@bracket", const := 76, doc := "`[x,y]` of two elements of a Lie algebra: their bracket (Mathlib `⁅x, y⁆`)" },
      { ty := P, op := .fn w!"@bracket", const := 89, doc := "`[g,h]` of two elements of a group: their commutator `g h g⁻¹ h⁻¹` (Mathlib `⁅g, h⁆`)" },
      { ty := SP, op := .abs, const := 85, doc := "`|G|`, `\\lvert H\\rvert` of a group or a subset: the number of its elements, `0` where it is infinite (Mathlib `Nat.card`)" },
      { ty := SP, op := .fn w!"@bracket", const := 87, doc := "`[G:H]`: the index of a subgroup `H` in a group or a subgroup `G` (Mathlib `Subgroup.index`)",
        dom := some (close <| lamT SP (fun _ => tt) fun g => lamT SP (fun _ => tt) fun h => and (k1 82 g) (k1 82 h)) },
      { ty := SP, op := .fn w!"@sumin", const := 127,
        doc := "`\\sum_{x\\in A}f(x)` over the elements of a finite set `A` of elements of the type, of real numbers `f(x)` (Mathlib `∑ᶠ x ∈ A, f x`); a claim with it is meaningful where `A` is finite",
        dom := some (close <| lamT SP (fun _ => tt) fun a => lamT (P ⟶ .real) (fun _ => tt) fun _ => k1 101 a) },
      { ty := SP, op := .fn w!"@prodin", const := 128,
        doc := "`\\prod_{x\\in A}f(x)` over the elements of a finite set `A` of elements of the type (Mathlib `∏ᶠ x ∈ A, f x`); meaningful where `A` is finite",
        dom := some (close <| lamT SP (fun _ => tt) fun a => lamT (P ⟶ .real) (fun _ => tt) fun _ => k1 101 a) },
      { ty := SP, op := .fn w!"Z", const := 84, doc := "`Z(G)`: the centre of a group" },
      { ty := SP, op := .decor w!"\\overline", const := 10, doc := "`\\overline{A}` of a subset of a topological space: its closure (Mathlib `closure`)" },
      { ty := SP, op := .fn w!"char", const := 108, doc := "`\\operatorname{char}(K)`: the characteristic of a ring or a field (Mathlib `ringChar`)",
        dom := some (setP (k1 94)) },
      { ty := SP, op := .add, const := 109, doc := "`I+J` of two subsets of a type with an addition (two ideals, two subspaces): the sums `a + b` (Mathlib `I + J` of sets)" },
      { ty := SP, op := .mul, const := 110, doc := "`HK` of two subsets of a type with a multiplication (two subgroups): the products `h k` (Mathlib `H * K` of sets)" },
      { ty := PQ, op := .fn w!"\\ker", const := 102, doc := "`\\ker\\varphi` of a map of groups: the elements that it sends to `1` (Mathlib `MonoidHom.ker`, as a set)" },
      { ty := PQ, op := .fn w!"\\@quot", const := 111, doc := "`$G/N$` for a group `G` and a normal subgroup `N`: the quotient group. The sentence binds a group with a surjective homomorphism from `G` whose kernel is `N`, and the Lean statement has Mathlib's `G ⧸ N` with `QuotientGroup.mk`" },
      { ty := PQ, op := .fn w!"\\@quot", const := 112, doc := "`$R/I$` for a commutative ring `R` and an ideal `I`: the quotient ring. The sentence binds a commutative ring with a surjective ring homomorphism from `R` whose kernel is `I`, and the Lean statement has Mathlib's `R ⧸ I` with `Ideal.Quotient.mk I`" },
      { ty := RP, op := .fn w!"\\@eqrel", const := 117,
        doc := "a relation that the article defines, where `$X/{\\sim}$` is the quotient by it: the claim is meaningful where it is an equivalence relation (Lean `Equivalence`), and the Lean statement has `Quotient ⟨r, h⟩` for a proof `h` of that",
        dom := some (close <| lamT RP (fun _ => tt) fun r => k1 115 r) },
      { ty := PQ, op := .fn w!"\\@relquot", const := 116, doc := "`$X/{\\sim}$` (`$X/R$`) for an equivalence relation on `X`: the set of its classes. The sentence binds a type with a surjective map from `X` under which two elements have the same value where they are related, and the Lean statement has Lean's `Quotient s` with `Quotient.mk s` for the `Setoid` `s` of the relation; `$[x]$` is the class of `x`" },
      { ty := PQ, op := .fn w!"\\ker", const := 103, doc := "`\\ker\\varphi` of a map of rings or of modules: the elements that it sends to `0` (Mathlib `RingHom.ker`, `LinearMap.ker`, as a set)" },
      { ty := PQ, op := .fn w!"im", const := 36, doc := "`\\operatorname{im}\\varphi`: the set of the values of a map (Mathlib `Set.range`)" },
      { ty := P, op := .fn w!"@inner", const := 75, doc := "`\\langle x,y\\rangle` in an inner product space over the complex numbers: a complex number (Mathlib `inner ℂ x y`)" },
      { ty := SP, op := .fn w!"\\dim", const := 63, doc := "`\\dim V`, `\\dim U` of a vector space or a subspace (Mathlib `Module.finrank K`)" },
      { ty := MAT, op := .add, const := 242, doc := "`A+B` of two square matrices" },
      { ty := MAT, op := .sub, const := 253, doc := "`A-B` of two square matrices" },
      { ty := MAT, op := .neg, const := 254, doc := "`-A` of a square matrix" },
      { ty := MAT, op := .mul, const := 241, doc := "`AB` of two square matrices (Mathlib `A * B`)" },
      { ty := MAT, op := .pow, const := 255, doc := "`A^k` of a square matrix, `k` natural",
        dom := some (close <| lamT MAT (fun _ => tt) fun _ => lamR fun n => isNat n) },
      { ty := MAT, op := .decor w!"^\\top", const := 240, doc := "`A^\\top` of a square matrix: its transpose" },
      { ty := POL, op := .call, const := 195, doc := "`f(a)` of a polynomial and an element of its ring: its value (Mathlib `Polynomial.eval a f`)" },
      { ty := POL, op := .add, const := 201, doc := "`f+g` of two polynomials (Mathlib `f + g`)" },
      { ty := POL, op := .sub, const := 202, doc := "`f-g` of two polynomials" },
      { ty := POL, op := .mul, const := 203, doc := "`fg` of two polynomials" },
      { ty := POL, op := .neg, const := 204, doc := "`-f` of a polynomial" },
      { ty := POL, op := .pow, const := 205, doc := "`f^n` of a polynomial, `n` natural",
        dom := some (close <| lamT POL (fun _ => tt) fun _ => lamR fun n => isNat n) },
      { ty := P, op := .le, const := 43, doc := "`x\\le y` (`x\\ge y`) in an ordered set" },
      { ty := P, op := .lt, const := 44, doc := "`x<y` (`x>y`)" },
      { ty := PQ, op := .fn w!"@image", const := 34, doc := "`f(A)` of a map and a set of elements of its domain (Mathlib `f '' A`)" },
      { ty := PQ, op := .fn w!"@preimage", const := 35, doc := "`f^{-1}(B)` of a map and a set of elements of its codomain (Mathlib `f ⁻¹' B`)" },
      { ty := P, op := .mul, const := 0, doc := "`x y` in a type with a multiplication (Mathlib `x * y`)" },
      { ty := P, op := .inv, const := 1, doc := "`x^{-1}` in a type with an inverse (Mathlib `x⁻¹`)" },
      { ty := P, op := .pow, const := 2, doc := "`x^n` for a natural number `n` in a monoid (Mathlib `x ^ n`)",
        dom := some (close <| lamT P (fun _ => tt) fun _ => lamR fun n => isNat n) },
      { ty := P, op := .add, const := 3, doc := "`x + y` in a type with an addition" },
      { ty := P, op := .neg, const := 4, doc := "`-x`" },
      { ty := P, op := .sub, const := 5, doc := "`x - y`" },
      { ty := P, op := .fn w!"@tendsto", const := 69, doc := "`x_n\\to a` for a sequence in a topological space and a point of it (Mathlib `Filter.Tendsto x atTop (nhds a)`)" },
      { ty := P, op := .fn w!"d", const := 23, doc := "`d(x,y)`, the distance of a metric space (Mathlib `dist x y`)" }] ++ Segments.methods }

end Leanify.Types
