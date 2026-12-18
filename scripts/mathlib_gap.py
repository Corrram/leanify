#!/usr/bin/env python3
"""What Mathlib has and the vocabulary does not: the ledger and its summary.

    python scripts/mathlib_gap.py            # run `lake exe mathlibgap` twice, then join
    python scripts/mathlib_gap.py --reuse    # join the raw data of the last run again

`lake exe mathlibgap` (MathlibGapMain.lean) writes the raw data to `.mathlib-gap/`: every
definition, structure, class and inductive type of Mathlib's mathematical folders with the
heads of the types of its arguments and result (`mathlib.jsonl`), and the Mathlib declarations
that the vocabulary means (`leanify.jsonl`, from tests/ModelsCheck/Check.lean). This script
joins them with Mathlib's curated lists (`docs/undergrad.yaml`, `docs/overview.yaml`), sorts
every object into a shape, and writes

Covered are the Mathlib declarations that the vocabulary means (with the ones that its own
definitions are made of) and the ones that the glossary names as the notion of a phrase.

* `mathlib-gap/ledger.tsv`: one row per object that is not covered, is not an instance or a
  generated declaration, and is not blocked: its status (`open`, or what work on it recorded:
  `done`, `stuck`, `skip`; these and the `note` survive a new run), its shape, its phrase in
  Mathlib's lists, the classes it needs that the vocabulary does not give yet, and the nearest
  covered object; the blocked rows, with what blocks them, are `.mathlib-gap/blocked.tsv`;
* `docs/mathlib-gap.md`: the counts, by shape, by folder, what blocks most, the curated lists,
  and the first open items.

The shapes (docs/mathlib-gap.md says what each recipe is):

* `class-prop`: a class that is a property of a type (`CompactSpace X`): an adjective of types.
* `class-data`: a class that is a structure on a type (`Group G`): a noun of types.
* `pred`: a property of objects (`IsCompact s`, `Nat.Prime p`): an adjective or a relation.
* `func`: a function or a constant (`riemannZeta s`, `Real.pi`, `Matrix.det A`).
* `method`: an operation of a class (`Inner.inner`), read on the types with the class.
* `type`: a type built from types (`Subgroup G`, `E →L[𝕜] F`, `MeasureTheory.Measure α`) or
  a field of one: the core cannot bind its objects yet, so these are blocked as a whole.

An object is `open` when every type of its explicit arguments and of its result is one the
core reads (READABLE below, or a type that a sentence binds), and `blocked` otherwise; `needs`
names the types that are missing. A class that an object asks for (`[CommSemiring R]`) is
given when the vocabulary has it or a class that gives it (`CommRing`); `classes_missing`
names the others, which come first. Open objects are ranked by the curated lists (the
undergraduate list, then the overview), then those with no missing class, then by how many
statements of Mathlib mention them.
"""
import collections
import csv
import json
import math
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RAW = os.path.join(ROOT, ".mathlib-gap")
LEDGER = os.path.join(ROOT, "mathlib-gap", "ledger.tsv")
BLOCKED = os.path.join(RAW, "blocked.tsv")
SUMMARY = os.path.join(ROOT, "docs", "mathlib-gap.md")
MATHLIB = os.path.join(ROOT, ".lake", "packages", "mathlib")

# The types whose objects the core reads in a sentence: numbers (as real numbers, with a
# condition), real and complex functions, sets, finite sets, vectors (`Fin n → ℝ`), matrices,
# polynomials, permutations, graphs on `Fin n`, points of the plane, pairs. `#` is a type that
# a sentence binds with Mathlib's classes (`Let $G$ be a group`); `Prop` and `Type` are sorts.
READABLE = {
    "Real", "Nat", "Int", "Rat", "Complex", "Prop", "Type", "#",
    "Set", "Finset", "Fin", "Prod", "Matrix", "Polynomial", "Equiv.Perm",
    "SimpleGraph", "EuclideanSpace", "unitInterval",
}

# Types that the core binds since the ledger was first made: measures (`a measure on $X$`) and
# the morphisms between two objects of a category (`$f\colon X\to Y$`).
READABLE |= {"MeasureTheory.Measure", "Quiver.Hom"}

# Category theory (2026-12-09): the functors between two small categories of an article (`Let
# $F\colon C\to D$ be a functor.`, the sort `C ⥤ D`, `F(X)`, `F(f)`, `G\circ F`) and the opposite of
# a category (`C^{\mathrm{op}}`, a type of the article that the translator states as `Cᵒᵖ`); the natural
# transformations between two functors are the morphisms of the category of functors.
READABLE |= {"CategoryTheory.Functor", "Opposite", "CategoryTheory.NatTrans"}

# Cochain complexes of a category with zero morphisms (2026-12-09): `Let $K$ be a cochain complex in $C$.`
# (`CochainComplex C ℤ`, a `HomologicalComplex` of the shape `ComplexShape.up ℤ`), its object and differential in
# degree `n` (`K.X n`, `K.d n (n+1)`; the index is a number of the article, an integer where a sentence says so).
READABLE |= {"CochainComplex", "HomologicalComplex"}

# Types built by an operator name (agent OX, 2026-12-10): `$\mathrm{Arr}(C)$` of a category (Mathlib's `Arrow C`)
# and `$\mathrm{Sub}(X)$` of an object (`Subobject X`, ordered by inclusion), types of the article that the translator
# states as Mathlib's (`Translate.builtNamed`, roles `built:Arr`, `built:Sub`).
READABLE |= {"CategoryTheory.Arrow", "CategoryTheory.Subobject"}

# Sorts built from types (wave 3, batch S): classes of the field `types` used as type
# constructors, as `polynomial` is: `a list of elements of $X$` (`List X`), `a multiset of
# elements of $X$` (`Multiset X`), `a formal power series over $R$` (`PowerSeries R`); a list
# or a multiset of natural numbers is one of real numbers whose entries are natural numbers.
READABLE |= {"List", "Multiset", "PowerSeries"}
# (batch KN) `an unordered pair of elements of $X$` (`Sym2 X`), `a top-extended element of $X$`
# (`WithTop X`), `a bottom-extended element of $X$` (`WithBot X`).
READABLE |= {"Sym2", "WithTop", "WithBot"}
# (batch KN, checkpoint 2) Sorts of two types, read at every two types of an article that fit
# them: `the disjoint union of $A$ and $B$` (`Sum X Y`), `a finitely supported family on $X$
# with values in $M$` (`Finsupp X M`), `a multivariate polynomial over $R$ with variables in
# $X$` (`MvPolynomial X R`).
READABLE |= {"Sum", "Finsupp", "MvPolynomial"}
# (batch OP) `an optional element of $X$` (`Option X`, a type with a point adjoined); an `Option`-valued
# function is read as a partial function (a notion defined where its value is `some`), and an `Option`-valued
# argument as a map with a domain set.
READABLE |= {"Option"}

# Tensor products (batch MN): `$M\otimes_R N$` of two modules over a commutative ring of an article is a type of the
# article (a module over `R` with the class `Leanify.Types.MNTensorOf R M N T`), which the translator states as Mathlib's
# `M ⊗[R] N`; `$m\otimes n$` is the pure tensor `m ⊗ₜ[R] n`.
READABLE |= {"TensorProduct"}
# (batch KS) `a multivariate power series over $R$ with variables in $X$` (`MvPowerSeries X R`), a sort of
# two types; the extended nonnegative real numbers `[0,\infty]` (`ENNReal`), a base type of the field `types`
# with its notation (`\infty`, `+`, `\le`, a nonnegative real number as an element); the extended natural
# numbers (`ENat`, `an extended natural number`), a base type the same way.
READABLE |= {"MvPowerSeries", "ENNReal", "ENat"}
# (batch KT) the extended real numbers `[-\infty,\infty]` (`EReal`, `an extended real number`), a base type of the
# field `types` the same way (`+`, `-`, `\le`, `\exp`, a real number as an element).
READABLE |= {"EReal"}

# Large categories as sorts of the vocabulary (agent LZ, 2026-12-09): the schemes, a sort in `Type 1`
# with the category class at its universe (`Let $X$ and $Y$ be schemes and let $f\colon X\to Y$ be a
# proper morphism.`, `Leanify.Types.LZSchemeOf`); their morphisms are `Quiver.Hom`.
READABLE |= {"AlgebraicGeometry.Scheme"}
# (the same for the categories of commutative rings, rings, topological spaces, groups, abelian groups and simplicial
# sets: `Let $R$ be an object of the category of commutative rings.`, `Let $X$ be a simplicial set.`; agent LZ)
READABLE |= {"CommRingCat", "RingCat", "TopCat", "GrpCat", "AddCommGrpCat", "SSet"}

# Structures chosen on objects of a category (batch VY): `Let $\mu$ be a monoid structure on $X$.` binds `μ :
# MonObj X` (a sort indexed by the object, the guard of role `guard1`); the same for additive monoid, comonoid,
# group, additive group, bimonoid and Hopf monoid structures and chosen duals; `an exact pairing of $X$ with $Y$`
# (`ExactPairing X Y`) and `a structure morphism of $X$ over $S$` (`OverClass X S`), indexed by two objects.
READABLE |= {"CategoryTheory.MonObj", "CategoryTheory.AddMonObj", "CategoryTheory.ComonObj", "CategoryTheory.GrpObj",
             "CategoryTheory.AddGrpObj", "CategoryTheory.BimonObj", "CategoryTheory.HopfObj", "CategoryTheory.HasLeftDual",
             "CategoryTheory.HasRightDual", "CategoryTheory.ExactPairing", "CategoryTheory.OverClass"}

# Types whose objects a sentence does not bind, but says through an object the core reads and
# a property; the meaning chooses the bundled object (`if h : ∃ K : Subgroup G, ↑K = s then …
# (Classical.choose h) else …`), and a result of such a type is said by its coercion. A row
# that needs only these is `open`; `needs` says which device (`via:subset(Subgroup)`).
DEVICES = {
    "subset": """Subgroup AddSubgroup Submonoid AddSubmonoid Subring Subsemiring Subfield Submodule
        Ideal Subalgebra IntermediateField Subsemigroup AddSubsemigroup NonUnitalSubring
        NonUnitalSubalgebra NonUnitalSubsemiring StarSubalgebra LieSubalgebra LieSubmodule LieIdeal
        Sublattice TopologicalSpace.Opens TopologicalSpace.Closeds TopologicalSpace.Compacts
        TopologicalSpace.NonemptyCompacts TopologicalSpace.PositiveCompacts
        TopologicalSpace.Clopens""",
    "map": """MonoidHom AddMonoidHom RingHom LinearMap AlgHom ContinuousLinearMap ContinuousMap MulHom
        AddHom NonUnitalRingHom OrderHom ZeroHom OneHom MonoidWithZeroHom StarAlgHom LieHom
        BoundedContinuousFunction ContinuousMultilinearMap MultilinearMap
        Module.End Module.Dual LinearMap.BilinForm LocallyConstant AffineMap ContinuousAffineMap
        AlternatingMap ContinuousAlternatingMap ProbabilityTheory.Kernel SchwartzMap
        ZeroAtInftyContinuousMap CompactlySupportedContinuousMap ContinuousMapZero
        NormedAddGroupHom LinearIsometry AddChar MulChar AbsoluteValue RingNorm Valuation
        NonUnitalAlgHom NonUnitalStarAlgHom Derivation""",
    "bijection": """Equiv LinearEquiv AlgEquiv RingEquiv MulEquiv AddEquiv Homeomorph MeasurableEquiv
        OrderIso ContinuousLinearEquiv IsometryEquiv
        LinearIsometryEquiv AffineEquiv ContinuousAffineEquiv UniformEquiv StarAlgEquiv
        NonUnitalAlgEquiv DilationEquiv LieEquiv RelIso OrderRingIso""",
    "injection": "Function.Embedding OrderEmbedding RelEmbedding",
    # (a positive number, a unit, an invertible matrix: an element of the readable type with
    # the property; `Units` and the groups of matrices are determined by their value)
    "member": """Subtype Set.Elem NNReal PNat Units AddUnits Matrix.GeneralLinearGroup
        Matrix.SpecialLinearGroup Circle""",
    "sets of subsets": "Filter",
    # (an isomorphism `e : X ≅ Y` of a category: the morphism `f = e.hom` with `IsIso f`, `∃ e : X ≅ Y,
    # e.hom = f ∧ P e`, unique by `Iso.ext`; a result of the type by its morphism `.hom`; an isomorphism of
    # functors is one of the category of functors)
    "isomorphism": "CategoryTheory.Iso",
    # (an adjunction `F ⊣ G`, an equivalence `C ≌ D`: said of the functors, `Nonempty (F ⊣ G)`,
    # `F.IsEquivalence` / `Nonempty (C ≌ D)`; a result by its functors)
    "adjunction": "CategoryTheory.Adjunction CategoryTheory.Equivalence",
    # (an element of a quotient is said by a representative: `q : R ⧸ I` is `x : R` with `q = mk x`, and ∀ and ∃
    # over classes are ∀ and ∃ over representatives; a map on the quotient is a map on `R` constant on classes; a
    # result in the quotient is said through `mk`, as the class of `x`, the set of its representatives
    # `{y | mk y = mk x}` (`the residue class of $x$ modulo $I$`, `the left coset of $x$ modulo $H$`), or as an
    # equation of classes (`$f$ is ae-equivalent to $g$ under $\mu$`); `ZMod n` is the integers modulo `n`, its
    # results by their representative in `0, …, n-1` (`ZMod.val`); `AEEqFun` the maps up to a.e. equality)
    "class": "HasQuotient.Quotient Quotient ZMod MeasureTheory.AEEqFun",
    # (a basis is a family of vectors with a property: `B : Basis ι R M` is the family `v : ι → M` with
    # `∃ B : Basis ι R M, ⇑B = v` (`an indexed basis`, `an orthonormal indexed basis`); a basis is determined by its
    # vectors (`DFunLike.coe_injective`), so ∃ and ∀ agree, and a value at the basis is taken of the chosen one, with
    # a default where the family is none (`the coordinate of $x$ at $i$ with respect to $v$`))
    "family": "Module.Basis OrthonormalBasis",
    # (a type synonym is the same type with other structure: an element of `αᵐᵒᵖ`, `αᵃᵒᵖ`, `Multiplicative α`,
    # `Additive α`, `αᵒᵈ`, `Lex α`, `ULift α` is said by its value in `α` (`op x` by `x`); the maps between a type and its
    # synonym are the identity, and what is carried along a synonym is the same map or set on values (Lean plumbing,
    # skipped with that reason))
    "synonym": "MulOpposite AddOpposite Multiplicative Additive OrderDual Lex ULift",
    # (a partial bijection `e : PartialEquiv α β` (`PartialHomeomorph`, `OpenPartialHomeomorph`) is NOT determined by
    # its map, its inverse outside the target is free: it is said by its map with its source and target and by its
    # existence, `∃ e, ⇑e = f ∧ e.source = s ∧ e.target = t` (`$f$ is a partial bijection from $s$ onto $t$`, `a partial
    # homeomorphism`), with its inverse map where a sentence names it (`$g$ is an inverse to $f$ as a partial bijection
    # from $s$ onto $t$`, unique then); a value of the type, the chart at a point, by its map, domain and image)
    "partial bijection": "PartialEquiv PartialHomeomorph OpenPartialHomeomorph",
    # (a class of morphisms `W : MorphismProperty C`: the set of its morphisms with their ends, `Set (Σ X Y, X ⟶
    # Y)`, through which Mathlib's is said (`UMorphismPropertyOf W`), `$f\in W$` of a morphism; a class of objects
    # `P : ObjectProperty C`: a subset of the category, `fun X => X ∈ A`)
    "class of morphisms": "CategoryTheory.MorphismProperty",
    "class of objects": "CategoryTheory.ObjectProperty",
    # (a limit of a functor said by its point, `∃ c : Cone F, c.pt = L ∧ Nonempty (IsLimit c)`, and a colimit;
    # a fork by its morphism: `$e$ is an equalizer of $f$ and $g$`, a coequalizer, a kernel, a cokernel)
    "limit": "CategoryTheory.Limits.Cone CategoryTheory.Limits.Cocone CategoryTheory.Limits.IsLimit CategoryTheory.Limits.IsColimit",
    "fork": "CategoryTheory.Limits.Fork CategoryTheory.Limits.Cofork CategoryTheory.Limits.KernelFork CategoryTheory.Limits.CokernelCofork",
    # (a short complex `S : ShortComplex C` of a category with zero morphisms: said by its two morphisms `f`, `g`
    # with `g ∘ f = 0`, `$f$ is exact before $g$`; an arrow `Arrow C` by its morphism with its ends (`ArrowsOf C`,
    # `Σ X Y, X ⟶ Y`), an object of `Over X` (`Under X`) by its morphism into (out of) `X`)
    # (a finitely supported map `f : α →₀ M` is said by its function `α → M` with a finite support, `∃ g : α →₀ M,
    # ⇑g = f`, unique by `DFunLike.coe_injective`; of a family (`Π₀ i, A i`, `⨁ i, A i`) by its section `s : ι → E` into
    # the family given as one type (`TypeFamilyOf ι E`, batch L), with `s i` in the member at `i` and finitely many `s i`
    # not `0`; batch MN)
    "finitely supported": "Finsupp DFinsupp DirectSum",
    # (an element of `Σ i, A i` is an element of the family given as one type, `TypeFamilyOf ι E`: `Sigma.mk i a` is
    # the element `a` of the member at `i`, `Sigma.fst` its index; batch MN)
    "disjoint union": "Sigma PSigma",
    "short complex": "CategoryTheory.ShortComplex",
    "arrow": "CategoryTheory.Arrow CategoryTheory.Over CategoryTheory.Under",
    # (the shape of a complex: `ComplexShape.up ℤ`, which the noun `cochain complex` fixes)
    "complex shape": "ComplexShape",
    # (an object of a large concrete category by the type of the article that it bundles: `R : CommRingCat` is
    # `CommRingCat.of R` of a commutative ring of the article (every object is one, `CommRingCat.of R.carrier`), a
    # morphism by its ring homomorphism (`CommRingCat.ofHom`, the map device): `the spectrum of $R$` is
    # `Spec (CommRingCat.of R)`; agent LZ)
    "bundle": "CommRingCat",
    # VD
    # (a functor to sets `F : J ⥤ Type`, and a presheaf `F : Cᵒᵖ ⥤ Type`, is one type over the category, the disjoint
    # union of the sets `F.obj j` with the maps between them (`VDFunctorFamilyOf J E`, `VDPresheafFamilyOf C E`: `a
    # set-valued functor over $J$`, `a presheaf of sets over $C$`); an element of `F.obj j` is an element of it over
    # `j` (its fibre index); `F.obj` of other functors is the notation `F(X)`)
    "set-valued functor": "CategoryTheory.Functor.obj",
    # (a relation `r : HomRel C`: a relation of the morphisms of `C` that relates only parallel ones, `a hom-relation
    # of $C$`, `VDHomRel`)
    "morphism relation": "HomRel",
    # (data that a universal property fixes, said of its morphisms: a cone by its legs, `IsTerminal X`, `IsLimit c` and
    # the like by `Nonempty`: `$q$ is product-forming beside $p$`, `$h$ is pullback-forming beside $k$ over $f$ and $g$`,
    # `$i$ is left-homology-forming beside $k$ for $f$ and $g$`, `$r$ is splitting-forming beside $s$ for $f$ and $g$`;
    # a row that takes such data takes the morphisms, and a `Homotopy f g` is said by its existence)
    "legs": """CategoryTheory.Limits.IsTerminal CategoryTheory.Limits.IsInitial
        CategoryTheory.Limits.PullbackCone CategoryTheory.Limits.PushoutCocone CategoryTheory.Limits.BinaryFan
        CategoryTheory.Limits.BinaryCofan CategoryTheory.Limits.Fan CategoryTheory.Limits.Cofan
        CategoryTheory.Limits.BinaryBicone CategoryTheory.Limits.Bicone
        CategoryTheory.ShortComplex.LeftHomologyData CategoryTheory.ShortComplex.RightHomologyData
        CategoryTheory.ShortComplex.HomologyData CategoryTheory.ShortComplex.Splitting Homotopy""",
    # (an embedding of complex shapes by its map of the indices and the relations of the two shapes, `$f$ is
    # shape-embedding for $R$ and $S$`; a complex along one by the embeddings of `ℕ` into `ℤ` at a degree `p`
    # (`embeddingUpIntLE p`), since a complex of an arbitrary shape is no object of an article)
    "shape embedding": "ComplexShape.Embedding",
    # (the elements of an object of a concrete category are the elements of the type that the object bundles,
    # checked on the constructors of the vocabulary in tests/ModelsCheck/Carriers.lean)
    "bundled carrier": """CategoryTheory.Bundled.α CommRingCat.carrier ModuleCat.carrier RingCat.carrier
        AddCommGrpCat.carrier GrpCat.carrier MonCat.carrier AddGrpCat.carrier Rep.V
        Preord.carrier PartOrd.carrier PartOrdEmb.carrier LinOrd.carrier Lat.carrier DistLat.carrier
        BoolAlg.carrier Frm.carrier HeytAlg.carrier CompleteLat.carrier MagmaCat.carrier
        AddMagmaCat.carrier Semigrp.carrier AddSemigrp.carrier AddMonCat.carrier AddCommMonCat.carrier
        CommMonCat.carrier CommGrpCat.carrier SemiRingCat.carrier CommSemiRingCat.carrier
        BoolRing.carrier SemimoduleCat.carrier AlgCat.carrier CommAlgCat.carrier BialgCat.carrier
        CommBialgCat.carrier HopfAlgCat.carrier FGModuleCat.carrier""",
    # (a morphism of schemes is a morphism of the category; a partial map from `X` to `Y` is a morphism `f : U ⟶ Y`
    # along a dominant open immersion `j : U ⟶ X`, `$f$ is partial-map-forming along $j$`; a rational map is said by a
    # partial map of its class, a partial isomorphism by two dominant open immersions of one scheme)
    "scheme morphism": "AlgebraicGeometry.Scheme.Hom",
    "partial map": """AlgebraicGeometry.Scheme.PartialMap AlgebraicGeometry.Scheme.RationalMap
        AlgebraicGeometry.Scheme.PartialIso""",
    # (the index type of a family of morphisms with one target, `Let $(f_i\\colon X_i\\to S)_{i\\in I}$ be a family of
    # morphisms`)
    "index set": "CategoryTheory.PreZeroHypercover.I₀",
}
# VA: the heads of the stage `devices`, teams A to C (mathlib-gap/agents/UNBLOCK_PLAN.md), in a block of their own; a
# device that the table above has is continued, and these are new:
# - partial map: a partially defined linear map `T : E →ₗ.[R] F` is said by a map `f` and its domain `D`
#   (`$f$ is linear on $D$`, `∃ T, T.domain = D ∧ ∀ x : T.domain, T x = f x`, unique); a result of the type by its map,
#   with the value 0 outside its domain, and its domain (`the operator closure of $f$ on $D$`, `the closure domain`);
# - adjoined root: `h : IsAdjoinRoot S f` is determined by its root, an element `a` of `S` (`$a$ is an adjoined root of
#   $f$`, `∃ h, h.root = a`); a value at `h` is taken of the chosen one;
# - point: a point of an object `X` of a category of spaces is a variable of a sort indexed by the object (`Σ X, X` with a
#   guard of role `guard1`: `Let $x$ be a point of $X$.` of a scheme is `x : X`); only the points of a scheme are read yet;
# - homotopy: `H : f.Homotopy g` is said by its existence, `$f$ is homotopic to $g$`.
DEVICES_VA = {
    "map": """QuadraticMap Representation.IntertwiningMap BialgHom Submonoid.LocalizationMap
        AddSubmonoid.LocalizationMap LieModuleHom QuadraticMap.Isometry GradedRingHom
        CoalgHom ContIntertwiningMap LinearMap.BilinMap OrderRingHom MulActionHom
        AddActionHom OrderAddMonoidHom OrderMonoidHom CentroidHom DistribMulActionHom
        OrderMonoidWithZeroHom StarMonoidHom ContinuousMonoidHom ContinuousAddMonoidHom
        ContDiffMapSupportedIn ContinuousAlgHom ContinuousLinearMapWOT BoundedLatticeHom
        SimpleGraph.Hom LatticeHom FrameHom InfHom SupBotHom InfTopHom SupHom
        CompleteLatticeHom RelHom BoundedOrderHom sSupHom TopHom BotHom""",
    "bijection": """OrderMonoidIso OrderAddMonoidIso CoalgEquiv BialgEquiv QuadraticMap.IsometryEquiv
        Representation.Equiv LieModuleEquiv StarRingEquiv StarMulEquiv
        AffineIsometryEquiv ContinuousMulEquiv ContinuousAddEquiv ContinuousAlgEquiv
        SimpleGraph.Iso""",
    "injection": "SimpleGraph.Embedding",
    "partial map": "LinearPMap",
    "adjoined root": "IsAdjoinRoot IsAdjoinRootMonic",
    "point": "TopCat.carrier",
    "homotopy": "ContinuousMap.Homotopy",
}
for _d, _hs in DEVICES_VA.items():
    DEVICES[_d] = (DEVICES[_d] + " " + _hs) if _d in DEVICES else _hs
# QA: sorts of the field `types` (`Let $f$ be a rational fraction over $K$.`, `a reduced word in $X$`,
# `a multivector over $M$`, `an algebraic tensor over $M$`, `a noncommutative polynomial`, `a clifford
# element over $q$`, `a polynomial residue over $R$`, `a localized element`, `a p-adic number`), each with the
# quadratic form, polynomial, submonoid, set of relators or prime that it is over as a part of it, where the type has one.
READABLE |= {"RatFunc", "FreeGroup", "PresentedGroup", "ExteriorAlgebra", "TensorAlgebra", "FreeAlgebra", "CliffordAlgebra",
             "AdjoinRoot", "Localization", "Abelianization", "Padic", "PadicInt", "PerfectClosure"}
# QA: devices. A subset: an affine subspace, a point of the prime spectrum (a prime ideal), a fractional ideal (a set of
# elements of the fraction field), a subspace. A map: a linear representation (a family of maps `r_g`),
# and a quadratic form. `LinearMap.GeneralLinearGroup` is a set of bijective linear maps, a Witt vector the sequence of
# its coefficients.
DEVICES["subset"] += " AffineSubspace PrimeSpectrum FractionalIdeal Subspace"
DEVICES["map"] += " Representation QuadraticForm"
DEVICES["bijection"] += " LinearMap.GeneralLinearGroup"
DEVICES["sequence"] = "WittVector"
# QC
# Cardinals, ordinals and the sets of ZFC are sorts in `Type 1` (`Let $\kappa$ be a cardinal.`, `Let $x$ be a ZFC set.`),
# and so are the objects over an alphabet or a language that names no type of the article by itself: `a first-order
# language`, `a first-order theory` (with its language, `Σ L, L.Theory`), `a first-order formula over $X$` (`Σ L, L.Formula
# X`), `a subgraph of $G$` (with its graph, `Σ G : SimpleGraph V, G.Subgraph`), `a Dyck word`, `a formal language over $X$`,
# `an automaton over $X$ with states in $S$` (deterministic, nondeterministic, with empty moves), `a context-free grammar
# over $X$`, `a regular expression over $X$`.
READABLE |= {"Cardinal", "Ordinal", "ZFSet", "FirstOrder.Language", "FirstOrder.Language.Theory",
             "FirstOrder.Language.Formula", "SimpleGraph.Subgraph", "DyckWord", "Language", "DFA", "NFA", "εNFA",
             "ContextFreeGrammar", "RegularExpression"}
# QC: devices
for _d, _hs in {
    # (a nonnegative rational number: a rational number with `0 ≤ q`)
    "nonnegative number": "NNRat",
    # Library.Numbers binds primes by their factorization property.
    # ModelsCheck.Devices proves the equivalence with this subtype.
    "prime number": "Nat.Primes",
    # (a substructure of a first-order structure: a subset that is one, `∃ N : L.Substructure M, ↑N = s`)
    "subset of a structure": "FirstOrder.Language.Substructure",
    # (a stream `ℕ → X`: a sequence, a map from the natural numbers)
    "sequence": "Stream'",
    # (a construction up to the choice, `Trunc`: the existence of what it constructs)
    "existence": "Trunc",
}.items():
    DEVICES[_d] = (DEVICES[_d] + " " + _hs) if _d in DEVICES else _hs
# QT: heads of topology, geometry, analysis and measure theory that an article says by an object the reader reads
# (batch QT1; docs in the entries of `Leanify/Library/Types.lean` with the Lean names `QT…`)
DEVICES |= {
    # (a manifold over a normed space `E` is one class of `E` and `M`: the model space is a subset of `E`; a tangent
    # vector is its coordinate vector in `E`, as `TangentSpace I x` is `E` in Mathlib)
    "manifold": """ModelWithCorners TangentSpace TangentBundle GroupLieAlgebra Bundle.RiemannianMetric
        Bundle.ContMDiffRiemannianMetric""",
    # (a sigma-algebra is the set of its sets, a filtration the family of these; the sigma-algebra of a space is its class)
    "sigma-algebra": "MeasurableSpace MeasureTheory.Filtration",
    # (the kind of a sum is a word of the phrase: `unconditionally`, `conditionally`, `symmetrically summable`)
    "kind of a sum": "SummationFilter",
    "cone": "ConvexCone PointedCone",
    # (a functional is a map into the scalars, a Stieltjes function and a degree-one lift are maps of the real line, a
    # Hilbert basis is the family of its vectors, a structomorphism is its map)
    "function": "StrongDual StieltjesFunction CircleDeg1Lift TestFunction HilbertBasis Structomorph",
    # (a distribution is a map from functions to numbers, what it does on test functions)
    "distribution": "TemperedDistribution Distribution",
    # (a second space with a chosen identification: `Let $C$ be a completion of $X$`)
    "second space": "UniformSpace.Completion StoneCech",
    "space with a groupoid": "StructureGroupoid",
    # (a point of the circle of length `T` is a real number)
    "periodic": "AddCircle",
}
# QT: a sort of the vocabulary (`Let $T$ be a tagged box prepartition over $I$`)
READABLE |= {"BoxIntegral.TaggedPrepartition"}
# QT: end
# JD
# Categories that Mathlib builds from a category, each the type of an operator name of the article at a bound category
# (`$P\in\mathrm{Kar}(C)$`, `$\mathrm{Mon}(C)$`, `\mathrm{Grp}(C)`, `\mathrm{Core}(C)`, `\mathrm{Sq}(C)`, …; batch JD1).
READABLE |= {"CategoryTheory.Idempotents.Karoubi", "CategoryTheory.Mon", "CategoryTheory.AddMon", "CategoryTheory.Comon",
             "CategoryTheory.CommMon", "CategoryTheory.Grp", "CategoryTheory.AddGrp", "CategoryTheory.CommGrp",
             "CategoryTheory.Bimon", "CategoryTheory.Core", "CategoryTheory.FreeGroupoid", "CategoryTheory.Square",
             "CategoryTheory.WithInitial", "CategoryTheory.WithTerminal", "CategoryTheory.MonoidalOpposite",
             "CategoryTheory.ThinSkeleton", "CategoryTheory.Paths", "CategoryTheory.Comonad"}
# JD: devices
for _d, _hs in {
    # (a graded object of `C` is a family of objects `$(X_i)_{i\in I}$`, a morphism of them a family of morphisms)
    "family": "CategoryTheory.GradedObject",
    # (an object of `Action V G` is an object `X` of `V` with a family of morphisms `$(r_g\colon X\to X)_{g\in G}$` that
    # acts on `X`; a morphism is one that is equivariant for the two actions)
    "family of endomorphisms": "Action",
    # (a subgroupoid is the class of its morphisms)
    "class of morphisms": "CategoryTheory.Subgroupoid",
    # (a functor to the finite sets is a set-valued functor of agent VD, one type over the objects, with finite fibres)
    "family of sets": "FintypeCat",
    # (an object of a category of categories, groupoids, quivers, pointed sets is a bound type with its class, and a
    # morphism of them the functor or the map)
    "bundled": """CategoryTheory.Cat CategoryTheory.Grpd CategoryTheory.Quiv CategoryTheory.ReflQuiv Pointed Bipointed TwoP""",
}.items():
    DEVICES[_d] = (DEVICES[_d] + " " + _hs) if _d in DEVICES else _hs
# JD: end
# JB: heads of topology, geometry, analysis and measure theory that an article says by an object the reader reads
# (round 1, batch JB1; docs in the entries of `Leanify/Library/Types.lean` with the Lean names `JB…`)
for _d, _hs in {
    # (a point of the half plane is a complex number with positive imaginary part, a function on it a map of the complex
    # numbers; a pair of periods is two of them)
    "complex number": "UpperHalfPlane PeriodPair",
    # (a point of the circle of length 1 and an angle are real numbers)
    "periodic": "UnitAddCircle Real.Angle",
    # (a sphere is its center and its radius)
    "center and radius": "EuclideanGeometry.Sphere",
    # (a vector measure, a signed measure and an outer measure are maps on the subsets)
    "map on subsets": "MeasureTheory.VectorMeasure MeasureTheory.SignedMeasure MeasureTheory.OuterMeasure",
    # (a simple function, a probability mass function, a system of convex weights, a seminorm, a flow and a functional are maps)
    "function": """MeasureTheory.SimpleFunc PMF Convexity.StdSimplex Seminorm RingSeminorm Flow Dilation WeakDual UniformFun""",
    # (a finite measure and a probability measure are measures with an adjective)
    "measure": "MeasureTheory.FiniteMeasure MeasureTheory.ProbabilityMeasure",
    # (a second space with a chosen identification: `Let $Y$ be a one-point compactification of $X$`)
    "second space": "OnePoint SeparationQuotient ConnectedComponents",
    # (a discrete quotient is its equivalence relation, an open normal subgroup and a box are subsets)
    "relation": "DiscreteQuotient",
    "subset": "BoxIntegral.Box",
    # (the product of the model spaces of two manifolds is never said)
    "manifold": "ModelProd",
}.items():
    DEVICES[_d] = (DEVICES.get(_d, "") + " " + _hs).strip()
# JB: end
# JA: heads of algebra and number theory (batch JA1; docs in the entries of `Leanify/Library/Types.lean` with the Lean
# names `JA…`). Sorts of the vocabulary: `Let $x$ be a Hahn series over $R$ with exponents in $G$`
READABLE |= {"MonoidAlgebra", "AddMonoidAlgebra", "HahnSeries", "Monoid.Coprod", "AddMonoid.Coprod", "GenContFract",
             "NumberField.mixedEmbedding.mixedSpace", "LaurentPolynomial", "Quaternion", "TrivSqZeroExt",
             "KaehlerDifferential", "Projectivization", "FreeAbelianGroup", "FreeAddGroup", "FreeCommRing"}
for _d, _hs in {
    # (an infinite place of `K` is a map of `K` to the real numbers, an automorphism of a group is its map)
    "map": "NumberField.InfinitePlace MulAut AddAut AddMonoid.End",
    # (an algebraic integer is an element of `K`, a value of a valuation in `ℤᵐ⁰` an integer, the order)
    "member": "NumberField.RingOfIntegers WithZero WithOne",
    # (a nonzero prime ideal, a two-sided ideal)
    "subset": "IsDedekindDomain.HeightOneSpectrum TwoSidedIdeal",
    # (a congruence is a relation on the group, the monoid, the ring)
    "relation": "Con AddCon RingCon",
    # (a class is the set of its elements)
    "class of elements": """ArchimedeanClass FiniteArchimedeanClass MulArchimedeanClass Associates
        MulAction.orbitRel.Quotient""",
    # (a word is a list of its letters)
    "list": "FreeMonoid FreeAddMonoid",
}.items():
    DEVICES[_d] = (DEVICES[_d] + " " + _hs) if _d in DEVICES else _hs
# JA, checkpoint 2 (batch JA2): `Let $x$ be an element of the unitization of $A$ over $R$`, `an element of the skew group algebra of
# $G$ over $R$`, `a module polynomial over $R$ with coefficients in $M$`
READABLE |= {"Unitization", "SkewMonoidAlgebra", "PolynomialModule"}
for _d, _hs in {
    # (a valuation ring of `K` and a star subalgebra are subsets)
    "subset": "ValuationSubring NonUnitalStarSubalgebra",
    # (an additive valuation is its map)
    "map": "AddValuation",
    # (a nonempty word is a list of its letters)
    "list": "FreeSemigroup FreeAddSemigroup",
}.items():
    DEVICES[_d] = (DEVICES[_d] + " " + _hs) if _d in DEVICES else _hs
# JA, checkpoint 3 (batch JA3): `Let $p$ be a skew polynomial over $R$`, `an ideal class of $R$`, `a Picard class of $R$`, `an element of
# the max-plus semiring of $A$`, `of the symmetric algebra of $M$ over $R$`, `of the free Lie algebra on $X$ over $R$`, `a ray in $V$ over $K$`
READABLE |= {"SkewPolynomial", "ClassGroup", "CommRing.Pic", "MaxTropical", "MinTropical", "SymAlg", "SymmetricAlgebra",
             "DividedPowerAlgebra", "DualNumber", "FreeRing", "FreeMagma", "FreeNonUnitalNonAssocAlgebra", "FreeLieAlgebra",
             "Module.Ray", "DivisibleHull", "Matrix.ProjGenLinGroup"}
for _d, _hs in {
    # (a saturated submonoid, a preordering of a ring, an ideal of a semigroup)
    "subset": "SaturatedSubmonoid SaturatedAddSubmonoid RingPreordering SemigroupIdeal AddSemigroupIdeal",
    # (a Gaussian integer is a complex number, a solution of the Pell equation its two integers)
    "member": "GaussianInt Pell.Solution₁",
    # (an ideal filter is a set of left ideals, a filtration a sequence of submodules, an affine basis and a triangle
    # the family of their points, a cubic and a linear recurrence their coefficients)
    "family": "IdealFilter Ideal.Filtration AffineBasis Affine.Triangle Cubic LinearRecurrence",
    # (a class of conjugate elements is the set of its elements)
    "class of elements": "ConjRootClass",
}.items():
    DEVICES[_d] = (DEVICES[_d] + " " + _hs) if _d in DEVICES else _hs
# JA, checkpoint 4 (batch JA4): `Let $\Phi$ be a root system in $V$`, `a Coxeter generating set of $W$`, `an affinely independent subset
# of $V$` (the simplex with this vertex set), `an oriented euclidean plane`, `a Dirichlet character modulo $N$`
for _d, _hs in {
    # (a root system is the set of its roots, a Coxeter system the set of its generators, a base the set of the simple roots, a
    # simplex the set of its vertices, a homogeneous ideal and a subideal with divided powers a subset with the property)
    "subset": """RootSystem RootPairing.Base CoxeterSystem Affine.Simplex HomogeneousIdeal
        DividedPowers.SubDPIdeal""",
    # (a Dirichlet character is a function on the integers)
    "map": "DirichletCharacter DividedPowers.DPMorphism",
    # (divided powers are the sequence of the maps `γ_n`)
    "sequence": "DividedPowers",
    # (an oriented plane is a space with its orientation)
    "oriented space": "Orientation",
}.items():
    DEVICES[_d] = (DEVICES[_d] + " " + _hs) if _d in DEVICES else _hs
# JA, checkpoint 5 (batch JA5): `Let $f$ be a Laurent series over $R$`, `a formal group law over $R$`, `an element of the universal enveloping
# algebra of $L$ over $R$`, `a projective subspace of $V$ over $K$`, `a generating set of $G$`, `a finite place`, `a Lie algebra two-cocycle`
READABLE |= {"LaurentSeries", "FormalGroup", "UniversalEnvelopingAlgebra"}
for _d, _hs in {
    # (a finite Galois subextension is the set of its elements, a generating set the set of the generators)
    "subset": "FiniteGaloisIntermediateField Projectivization.Subspace Group.Generators",
    # (a finite place is its absolute value, a cochain the map of two arguments)
    "map": "NumberField.FinitePlace LieModule.Cohomology.twoCochain LieModule.Weight LieDerivation ContRepresentation",
}.items():
    DEVICES[_d] = (DEVICES[_d] + " " + _hs) if _d in DEVICES else _hs
# JA: end
# JC
# Sorts of the field `types`: `a matroid on $X$` (with its ground set: `on $A$` for a subset `A`), `a multigraph on $V$ with
# edges in $E$`, `a partial map on $X$ with values in $Y$` (`a number-theoretic partial function` for `ℕ →. ℕ`), `a cyclic
# word over $X$`, `a monomial order on $X$`, `a Young diagram`, `a combinatorial line over $X$ with coordinates in $I$`, `a binary
# tree` (without labels, `BinaryTree Unit`), `a quiver morphism on $V$ with values in $W$`.
READABLE |= {"Matroid", "Graph", "PFun", "Cycle", "MonomialOrder", "YoungDiagram", "Combinatorics.Line", "BinaryTree",
             "Prefunctor"}
# JC: devices
for _d, _hs in {
    # (a relation `R : SetRel X Y`, a set of pairs, is the relation that the article binds, `Let $R$ be a relation from $X$ to
    # $Y$`; a `Setoid` is an equivalence relation)
    "relation": "SetRel Setoid",
    # (an upper set, a lower set and an order ideal: a subset with the property)
    "subset": "UpperSet LowerSet Order.Ideal",
    # (an ultrafilter: the set of its sets, `an ultrafilter on $X$`)
    "sets of subsets": "Ultrafilter",
    # (a closure operator: its map, `a closure operator on $X$`; one of `Set X` by what it makes of a subset, `the closed convex
    # hull of $A$`)
    "map": "ClosureOperator",
    # (a sign: the number `1`, `0` or `-1`)
    "sign": "SignType",
    # (a multiset of primes: `a multiset of prime numbers`)
    "multiset of numbers": "PrimeMultiset",
    # (a class of ZFC sets: the set of its members, `a ZFC class`)
    "class of sets": "Class",
    # (an increasing sequence of an omega-complete partial order)
    "increasing sequence": "OmegaCompletePartialOrder.Chain",
    # (the two-element set: a letter `x` or `x⁻¹` of a word, `a group word over $X$`, which is `List (X × Bool)`)
    "letter with a sign": "Bool",
    # (the one-element set: the label of a tree without labels, `BinaryTree Unit`)
    "one-element set": "Unit",
}.items():
    DEVICES[_d] = (DEVICES[_d] + " " + _hs) if _d in DEVICES else _hs
# JC: end
# JE: homological algebra, simplicial objects, triangulated categories
# JE: devices (a cofibrant object is an object with an adjective, a bounded below complex a complex with one; a pair of
# simplicial sets is a monomorphism `$i\colon A\to X$`)
DEVICES["objects of a model category"] = """HomotopicalAlgebra.CofibrantObject HomotopicalAlgebra.FibrantObject
    HomotopicalAlgebra.BifibrantObject"""
DEVICES["bounded below complex"] = "CochainComplex.Plus DerivedCategory.Plus"
DEVICES["pair of simplicial sets"] = "SSetPair"
# JE: sorts of the vocabulary (`Let $X$ be a simplicial object in $C$`, `Let $T$ be a triangle in $C$`, `Let $X$ be an
# object of the derived category of $C$`)
READABLE |= {"SimplexCategory", "CategoryTheory.SimplicialObject", "CategoryTheory.CosimplicialObject",
             "CategoryTheory.SimplicialObject.Augmented", "CategoryTheory.CosimplicialObject.Augmented",
             "CategoryTheory.Pretriangulated.Triangle", "CategoryTheory.Triangulated.TStructure", "DerivedCategory",
             "CategoryTheory.Abelian.SpectralObject", "CategoryTheory.Triangulated.SpectralObject",
             "CategoryTheory.Abelian.Preradical", "CategoryTheory.ShortComplex.SnakeInput"}
# JE: end
# JF: sites and elliptic curves. A Grothendieck topology on a category is a variable (`Let $J$ be a Grothendieck topology on
# $C$.`, agent LZ), and so is a precoverage; a Weierstrass curve over a ring is a sort (`Let $W$ be a Weierstrass curve over
# $R$.`), which `Affine`, `Projective` and `Jacobian` are other names of: the coordinates are in the words about its points.
READABLE |= {"CategoryTheory.GrothendieckTopology", "CategoryTheory.Precoverage", "WeierstrassCurve",
             "WeierstrassCurve.Affine", "WeierstrassCurve.Projective", "WeierstrassCurve.Jacobian"}
# JF: more large categories as sorts of the vocabulary (`Let $X$ be an object of the category of monoids.`, `… of the category
# of commutative algebras over $R$.`), as the ones of agent LZ; `Ab` is Mathlib's abbreviation of `AddCommGrpCat`; the
# gluing data of schemes (`Let $D$ be a gluing datum of schemes.`)
READABLE |= {"MonCat", "CommMonCat", "AddMonCat", "AddCommMonCat", "AddGrpCat", "CommGrpCat", "Ab", "CommAlgCat",
             "CommBialgCat", "CoalgCat", "SemimoduleCat", "FGModuleCat", "TopModuleCat", "AlgebraicGeometry.Scheme.GlueData"}
for _d, _hs in {
    # (a coverage and a pretopology are precoverages with a property, which they determine: `∃ L : Coverage C,
    # L.toPrecoverage = K`)
    "covering families": "CategoryTheory.Coverage CategoryTheory.Pretopology",
}.items():
    DEVICES[_d] = (DEVICES[_d] + " " + _hs) if _d in DEVICES else _hs
# JF, checkpoint 3: the categories of semigroups, magmas, semirings, boolean rings, finite groups, modules, algebras, bialgebras and
# Hopf algebras as sorts; the structure of a morphism of such a category is its arrow (`$g\colon X\to Y$`); the changes of
# variables of Weierstrass curves as a sort, and the points of the projective spectrum of a graded ring as subsets of the ring
READABLE |= {"Semigrp", "AddSemigrp", "MagmaCat", "AddMagmaCat", "SemiRingCat", "CommSemiRingCat", "BoolRing", "GrpWithZero",
             "FiniteGrp", "FiniteAddGrp", "ModuleCat", "AlgCat", "BialgCat", "HopfAlgCat", "CommHopfAlgCat",
             "WeierstrassCurve.VariableChange", "ProjectiveSpectrum"}
DEVICES["arrow"] += """ Semigrp.Hom AddSemigrp.Hom MagmaCat.Hom AddMagmaCat.Hom SemiRingCat.Hom CommSemiRingCat.Hom BoolRing.Hom
    MonCat.Hom CommMonCat.Hom AddMonCat.Hom AddCommMonCat.Hom GrpCat.Hom AddGrpCat.Hom CommGrpCat.Hom AddCommGrpCat.Hom RingCat.Hom
    CommRingCat.Hom ModuleCat.Hom SemimoduleCat.Hom AlgCat.Hom CommAlgCat.Hom BialgCat.Hom CommBialgCat.Hom HopfAlgCat.Hom
    CommHopfAlgCat.Hom CoalgCat.Hom"""
# (a property of morphisms with affine target is a class of morphisms of schemes, of which only these members count)
DEVICES["class of morphisms"] = DEVICES.get("class of morphisms", "") + " AlgebraicGeometry.AffineTargetMorphismProperty"
# JF, checkpoint 4: sieves, presieves, families of morphisms into an object, points of a site, open subschemes, sections over them,
# quasi-coherent ideal sheaves and sheaves of modules on schemes as sorts, each element with the object, the topology or the scheme
# that it is on
READABLE |= {"CategoryTheory.Sieve", "CategoryTheory.Presieve", "CategoryTheory.PreZeroHypercover", "CategoryTheory.GrothendieckTopology.Point",
             "AlgebraicGeometry.Scheme.Opens", "AlgebraicGeometry.Scheme.IdealSheafData", "AlgebraicGeometry.Scheme.Modules"}
# JF, checkpoint 5: open covers of schemes, rational maps, rational points and coordinate rings of Weierstrass curves, presheaves and
# sheaves of sets on a topological space as sorts, each element with the scheme, the curve or the space that it is on
READABLE |= {"AlgebraicGeometry.Scheme.OpenCover", "AlgebraicGeometry.Scheme.AffineOpenCover", "AlgebraicGeometry.Scheme.RationalMap", "WeierstrassCurve.Affine.Point",
             "WeierstrassCurve.Affine.CoordinateRing", "TopCat.Presheaf", "TopCat.Sheaf"}
# JF: end
# JB, checkpoint 3: the categories of spaces, of profinite and of seminormed groups, topological pairs, locally ringed and presheafed
# spaces, hyperreal numbers, the points of the Gromov-Hausdorff space and the cell structures as sorts
READABLE |= {"Profinite", "LightProfinite", "CompHaus", "Stonean", "Sequential", "CompactlyGenerated", "AlexDisc", "UniformSpaceCat",
             "CpltSepUniformSpace", "ProfiniteGrp", "ProfiniteAddGrp", "SemiNormedGrp", "SemiNormedGrp₁", "TopPair", "MeasCat",
             "AlgebraicGeometry.LocallyRingedSpace", "AlgebraicGeometry.PresheafedSpace", "Hyperreal", "GromovHausdorff.GHSpace",
             "Topology.RelCWComplex", "Topology.CWComplex"}
for _d, _hs in {
    # (maps and functions with an adjective or a noun; a content is a map on the subsets)
    "map": "AffineIsometry SpectralMap PseudoEpimorphism EsakiaHom LocallyBoundedMap Diffeomorph",
    "function": "RingNorm MulRingNorm GroupSeminorm AddGroupSeminorm",
    "map on subsets": "MeasureTheory.Content",
    "family": "PartitionOfUnity SmoothPartitionOfUnity CompactExhaustion SchauderBasis",
    # (a subcomplex, a cell, a Delone set and a closed convex cone are subsets)
    "subset": "Delone.DeloneSet Topology.RelCWComplex.Subcomplex Topology.RelCWComplex.cell ProperCone",
    "arrow": "SemiNormedGrp₁.Hom",
}.items():
    DEVICES[_d] = (DEVICES.get(_d, "") + " " + _hs).strip()
# JB: end (checkpoint 3)
# JB, checkpoint 4: locales, delta-generated and sheafed spaces as sorts; paths, power series, divisors, box integrals as maps and sets
READABLE |= {"Locale", "DeltaGenerated", "AlgebraicGeometry.SheafedSpace"}
for _d, _hs in {
    # (a path and a point derivation are maps with a noun; a formal multilinear series is the family of its values `p_n(y)`)
    "map": "Path PointDerivation",
    "function": "PseudoMetric ContDiffBump Function.locallyFinsuppWithin Function.locallyFinsupp",
    "map on subsets": "MeasureTheory.AddContent",
    "family": "FormalMultilinearSeries SeminormFamily BumpCovering UnconditionalSchauderBasis VitaliFamily",
    # (a generating family is a subset, a prepartition the collection of its boxes, a Dynkin system a collection of subsets)
    "subset": "StandardSubspace Group.Generators BoxIntegral.Prepartition MeasurableSpace.DynkinSystem",
    "second space": "T2Quotient",
}.items():
    DEVICES[_d] = (DEVICES.get(_d, "") + " " + _hs).strip()
# JB: end (checkpoint 4)
# JB5: light condensed sets and modules. A local trivialization is represented
# by its fibre coordinate. A restricted product is a subset of the choosing maps.
READABLE |= {"LightCondSet", "LightCondMod", "LightCondAb"}
DEVICES["map"] += " Bundle.Trivialization"
DEVICES["subset"] += " RestrictedProduct"
# The article binds the subgroup as a set, and can state invertibility as a unit
# condition. See tests/GapUnblockJA84, tests/GapDeviceQB3 and tests/ModelsCheck/Devices.lean.
DEVICES["subset"] += " Sylow"
DEVICES["unit condition"] = "Invertible"
DEVICES["bundled carrier"] += " Representation.Coinvariants"
# JB6: WithLp keeps the values and changes the norm. PreLp and PiLp are
# indexed families. The disjoint union represents the total space of a bundle.
DEVICES["synonym"] += " WithLp"
DEVICES["family"] += " PreLp PiLp"
DEVICES["member"] += " Bundle.TotalSpace"
# JB7: the two paths and the fixed endpoints belong to the homotopy.
# A compact Hausdorff space with property P carries its predicate P as well.
READABLE |= {"CompHausLike", "Path.Homotopy"}
DEVICES["subset"] += " TopologicalSpace.OpenNhds"
DEVICES["map"] += " ContMDiffMap Bundle.Pretrivialization"
DEVICES["class"] += " Path.Homotopic.Quotient"
# JB8: graph copies and cocompact continuous maps are maps with the indicated properties.
# Matrices have arbitrary index types. The sequence and arithmetic function sorts are
# the real cases, CauSeq ℝ abs and ArithmeticFunction ℝ (GapUnblockJB48–52).
READABLE |= {"CoxeterMatrix", "CauSeq", "ArithmeticFunction"}
DEVICES["map"] += " SimpleGraph.Copy CocompactMap"
# JB9: dependent sums retain the object and precoverage or topology, the two sinks
# of a refinement, and the covering sieve of an arrow. See GapUnblockJB53–56.
READABLE |= {"CategoryTheory.Precoverage.ZeroHypercover", "AlgebraicGeometry.Scheme.Cover",
             "CategoryTheory.PreOneHypercover", "CategoryTheory.PreZeroHypercover.Hom",
             "CategoryTheory.GrothendieckTopology.Cover", "CategoryTheory.GrothendieckTopology.Cover.Arrow"}
# JB10: one-hypercovers and refinements, relations in covers, sink classes,
# sections of set-valued presheaves, module presheaves, and local predicates.
READABLE |= {"CategoryTheory.GrothendieckTopology.OneHypercover", "CategoryTheory.PreOneHypercover.Hom",
             "CategoryTheory.GrothendieckTopology.Cover.Arrow.Relation", "CategoryTheory.PreZeroHypercoverFamily",
             "CategoryTheory.Presieve.FamilyOfElements", "PresheafOfModulesOfCommRing",
             "TopCat.LocalPredicate", "TopCat.PrelocalPredicate", "PresheafOfModules.Submodule", "PresheafOfModules.Elements"}
# JB11: realizers, spanning sequences, homotopies, darts, geometric complexes,
# binary patterns, square complex C-star matrices and vectors at infinite places.
READABLE |= {"Filter.Realizer", "MeasureTheory.Measure.FiniteSpanningSetsIn", "ContinuousMap.HomotopyRel",
             "SimpleGraph.Dart", "Geometry.SimplicialComplex", "SymbolicDynamics.FullShift.Pattern",
             "CStarMatrix", "NumberField.mixedEmbedding.realSpace"}
DEVICES["map"] += " ContinuousMap.HomotopyEquiv"
# JB12: topologies on orders and functions, groupoids, loop classes, unit tori,
# sobrification, closed real submodules and open additive subgroups.
READABLE |= {"Topology.WithUpperSet", "Topology.WithLowerSet", "FundamentalGroupoid", "FundamentalGroup",
             "UnitAddTorus", "TopologicalSpace.IrreducibleCloseds", "UniformOnFun", "PointwiseConvergenceCLM",
             "ClosedSubmodule", "OpenAddSubgroup"}
# JB13: spaces generated by paths, completions, complex measures, polygons,
# logarithmic vectors and real continuous functionals with uniform convergence.
READABLE |= {"GeneratedByTopCat", "ContinuousGeneratedByCat", "OpenSubgroup", "AbstractCompletion",
             "MeasureTheory.ComplexMeasure", "Polygon", "NumberField.InfinitePlace.Completion",
             "NumberField.Units.dirichletUnitTheorem.logSpace", "UniformConvergenceCLM"}
DEVICES["map"] += " Topology.ContinuousMapGeneratedBy"
# JB14: arbitrary subgroups of GL₂(ℝ), integral weights, weak FE-pairs with
# complex values, box-additive real functions and maps with extra properties.
READABLE |= {"ModularForm", "CuspForm", "SlashInvariantForm", "WeakFEPair", "BoxIntegral.BoxAdditiveMap"}
DEVICES["map"] += " PositiveLinearMap OmegaCompletePartialOrder.ContinuousHom"
# JB91: Spanning and total orthonormal systems, Finite Hilbert bases and orthonormal bases.
READABLE |= {"OrthonormalBasis.mk", "OrthonormalBasis.mkOfOrthogonalEqBot", "HilbertBasis.mk", "HilbertBasis.mkOfOrthogonalEqBot", "HilbertBasis.toOrthonormalBasis", "OrthonormalBasis.toHilbertBasis"}
# JB90: Product and algebra bases, Coordinate, matrix and exterior bases.
READABLE |= {"Module.Basis.prod", "Module.Basis.tensorProduct", "Module.Basis.symmetricAlgebra", "Module.Basis.tensorAlgebra", "FreeAlgebra.basisFreeMonoid", "Finsupp.basisSingleOne", "Module.Basis.matrix", "Module.Basis.ExteriorAlgebra", "Module.Basis.exteriorPower", "Pi.basisFun"}
# JB89: Choosing and extending bases, Finite bases and flags.
READABLE |= {"Module.Basis.ofSpan", "Module.Basis.extend", "Module.Basis.extendLe", "Module.Basis.ofVectorSpace", "Module.finBasis", "Module.finBasisOfFinrankEq", "Module.basisUnique", "Module.Basis.toFlag", "Module.Basis.flag"}
# JB88: Tempered distributions from functions and measures, Convolution and the Plancherel transform.
READABLE |= {"SchwartzMap.toTemperedDistributionCLM", "SchwartzMap.convolution", "HasCompactSupport.toSchwartzMap", "TemperedDistribution.derivCLM", "TemperedDistribution.delta", "MeasureTheory.Measure.toTemperedDistribution", "MeasureTheory.Lp.fourierTransformₗᵢ"}
# JB87: Fourier inversion and multipliers on the line, Fourier conjugation of operators.
READABLE |= {"SchwartzMap.fourierTransformCLM", "SchwartzMap.fourierMultiplierCLM", "SchwartzMap.smulLeftCLM", "SchwartzMap.bilinLeftCLM", "SchwartzMap.pairing", "FourierTransform.fourierCLM", "FourierTransform.fourierInvCLM", "FourierTransform.fourierEquiv", "FourierTransform.fourierCLE", "FourierTransform.fourierₗ", "FourierTransform.fourierInvₗ"}
# JB86: Differentiation and integration on Schwartz space, Translations, reflections and continuous inclusions.
READABLE |= {"SchwartzMap.derivCLM", "SchwartzMap.fderivCLM", "SchwartzMap.evalCLM", "SchwartzMap.integralCLM", "SchwartzMap.postcompCLM", "SchwartzMap.compCLMOfContinuousLinearEquiv", "SchwartzMap.compSubConstCLM", "SchwartzMap.toBoundedContinuousFunction", "SchwartzMap.toBoundedContinuousFunctionCLM", "SchwartzMap.toZeroAtInfty", "SchwartzMap.toZeroAtInftyCLM"}
# JB85: Joint distributions and disintegration, Mixtures and finite product measures, Random subsets and Gaussian vectors.
READABLE |= {"MeasureTheory.Measure.compProd", "MeasureTheory.Measure.fst", "MeasureTheory.Measure.snd", "MeasureTheory.Measure.IsCondKernel", "MeasureTheory.Measure.join", "MeasureTheory.Measure.pi", "MeasureTheory.Measure.pi'", "ProbabilityTheory.setBernoulli", "ProbabilityTheory.IsSetBernoulli", "ProbabilityTheory.multivariateGaussian"}
# JB84: Sections and marginals of kernels, Extension and relabelling of kernels.
READABLE |= {"ProbabilityTheory.Kernel.map", "ProbabilityTheory.Kernel.comapRight", "ProbabilityTheory.Kernel.prodMkLeft", "ProbabilityTheory.Kernel.prodMkRight", "ProbabilityTheory.Kernel.swapLeft", "ProbabilityTheory.Kernel.swapRight", "ProbabilityTheory.Kernel.sectL", "ProbabilityTheory.Kernel.sectR"}
# JB83: Markov and s-finite kernels, Products and marginal kernels.
READABLE |= {"ProbabilityTheory.IsMarkovKernel", "ProbabilityTheory.IsSFiniteKernel", "ProbabilityTheory.IsZeroOrMarkovKernel", "ProbabilityTheory.Kernel.discard", "ProbabilityTheory.Kernel.comp", "ProbabilityTheory.Kernel.compProd", "ProbabilityTheory.Kernel.prod", "ProbabilityTheory.Kernel.parallelComp", "ProbabilityTheory.Kernel.fst", "ProbabilityTheory.Kernel.snd"}
# JB82: Discrete probability laws, Continuous probability laws.
READABLE |= {"ProbabilityTheory.binomial", "ProbabilityTheory.geometricMeasure", "ProbabilityTheory.poissonMeasure", "ProbabilityTheory.bernoulliMeasure", "ProbabilityTheory.betaMeasure", "ProbabilityTheory.gammaMeasure", "ProbabilityTheory.paretoMeasure", "ProbabilityTheory.cauchyMeasure"}
# JB81: Simplicial spans and nondegenerate representatives.
READABLE |= {"SSet.S"}
# JB80: Generators from the universal lifting property, Letter counts in normal forms.
READABLE |= {"HNNExtension.NormalWord.consRecOn", "Monoid.PushoutI.NormalWord.consRecOn", "FreeGroupBasis.ofLift", "FreeAddGroupBasis.ofLift"}
# JB79: Intermediate fields, conjugate roots and orbits, Cyclotomic ring elements, Reduced polynomials and evaluation.
READABLE |= {"FiniteGaloisIntermediateField", "ConjRootClass", "MulAction.orbitRel.Quotient", "CyclotomicRing", "MvPolynomial.R", "MvPolynomial.evalᵢ"}
# JB78: Recursion on the rank of submodules, Hahn modules and series.
READABLE |= {"Submodule.inductionOnRank", "Submodule.inductionOnRankAux", "HahnModule.rec"}
# JB77: Ordered triangles and real rays, Sections along filters.
READABLE |= {"Affine.Triangle", "RayVector.coe", "Filter.Product.coeTC", "Filter.Germ.coeTail"}
# JB76: Lattice images of open subgroups, Descent through the coproducts in a cell attachment.
READABLE |= {"OpenSubgroup.hasCoeSubgroup", "OpenSubgroup.hasCoeOpens", "OpenAddSubgroup.hasCoeAddSubgroup", "OpenAddSubgroup.hasCoeOpens", "HomotopicalAlgebra.AttachCells.isColimit₁", "HomotopicalAlgebra.AttachCells.isColimit₂"}
# JB75: Real Hilbert structures and faces of cones, Cones on light profinite diagrams, Boxes including the empty box, Finite codes for augmented simplex indices.
READABLE |= {"HilbertSpace", "LightDiagram.isLimit", "BoxIntegral.Box.withBotCoe", "PointedCone.Face.toSubmodule", "Affine.Simplex.PointsWithCircumcenterIndex.proxyType"}
# JB74: Restrictions of simplicial cylinders, Inner horns and multiplication witnesses, Indices of the union product pairing.
READABLE |= {"SSet.innerHornInclusions", "SSet.PtSimplex.MulStruct.map", "SSet.RelativeMorphism.Homotopy.h", "SSet.Edge.InvStruct.invHomId", "SSet.prodStdSimplex.pairingCore.Type₁.index"}
# JB73: Strict Segal spines and fillings, Segal fillings in positive truncations, Concatenation in a strict Segal core.
READABLE |= {"SSet.StrictSegal.spineToSimplex", "SSet.Truncated.StrictSegal.spineToSimplex", "SSet.StrictSegalCore.concat"}
# JB72: Simplices of truncated edges and triangles, Arrows of paths in one-truncations.
READABLE |= {"SSet.Truncated.Edge.edge", "SSet.Truncated.Edge.CompStruct.simplex", "SSet.Truncated.Path₁.arrow", "SSet.Truncated.Path₁.vertex"}
# JB71: Simplicial pairs and representatives, Pairing bijections and faces, Ranks in simplicial pairings.
READABLE |= {"SSetPair", "SSet.N", "SSet.S", "SSet.Subcomplex.Pairing.I", "SSet.Subcomplex.Pairing.p", "SSet.Subcomplex.PairingCore.index", "SSet.Subcomplex.Pairing.RankFunction.rank", "SSet.Subcomplex.PairingCore.WeakRankFunction.rank"}
# JB70: Coproducts and pushouts in cell attachments, Stages of a relative cell complex.
READABLE |= {"HomotopicalAlgebra.AttachCells.cofan₁", "HomotopicalAlgebra.AttachCells.m", "HomotopicalAlgebra.AttachCells.g₁", "HomotopicalAlgebra.AttachCells.isColimit₁", "HomotopicalAlgebra.AttachCells.isColimit₂", "HomotopicalAlgebra.RelativeCellComplex.attachCells", "HomotopicalAlgebra.RelativeCellComplex.Cells.k"}
# JB69: Left homotopies, Right homotopies, Degrees in opposite categories.
READABLE |= {"HomotopicalAlgebra.Precylinder", "HomotopicalAlgebra.PrepathObject", "HomotopicalAlgebra.Precylinder.LeftHomotopy", "HomotopicalAlgebra.PrepathObject.RightHomotopy", "HomotopicalAlgebra.Precylinder.LeftHomotopy.h", "HomotopicalAlgebra.PrepathObject.RightHomotopy.h", "HomotopicalAlgebra.ReedyStructure.deg"}
# JB68: Marked points and blocks, Cells and comparison transformations.
READABLE |= {"PairReduction.logSizeBallStruct.finset", "PairReduction.logSizeBallStruct.point", "OrderedFinpartition.emb", "Topology.RelCWComplex.Subcomplex.I", "TopPair.HomologyPretheory.iso"}
# JB67: Restriction of sections, Final topologies and shrinking covers, Points and germs.
READABLE |= {"TopCat.PrelocalPredicate.pred", "TopCat.coconePtOfCoconeForget", "ShrinkingLemma.PartialRefinement.carrier", "TopCat.Presheaf.EtaleSpace.germ"}
# JB66: Inverse sequences of finite sets, Paths and restrictions to subspaces.
READABLE |= {"LightDiagram.cone", "LightDiagram.diagram", "LightDiagram.isLimit", "LightDiagram'.diagram", "TopPair.Homotopy.snd", "TopCat.Path.hom", "TopCat.Hom.hom'"}
# JB65: Compatibility of algebraic operations, Families of open sets, Finite topological spaces and bornologies.
READABLE |= {"GroupTopology.toTopologicalSpace", "AddGroupTopology.toTopologicalSpace", "RingTopology.toTopologicalSpace", "Sequential.toTop", "CompactlyGenerated.toTop", "TopCommRingCat.α", "TopCommRingCat.isCommRing", "TopCommRingCat.isTopologicalSpace", "FinTopCat.toTop", "FinTopCat.fintype", "Born.carrier", "Born.str"}
# JB64: Delone configurations, Distances in metric constructions.
READABLE |= {"Delone.DeloneSet.packingRadius", "Delone.DeloneSet.coveringRadius", "Delone.DeloneSet.carrier", "Metric.Snowflaking.val", "GromovHausdorff.AuxGluingStruct.metric"}
# JB63: Semilinear equivalences, Affine isometries.
READABLE |= {"ContinuousLinearEquiv.toLinearEquiv", "LinearIsometryEquiv.toLinearEquiv", "AffineIsometryEquiv.toAffineEquiv"}
# JB62: Vector-valued Bessel potentials, Support of test functions, Tags and partitions of boxes.
READABLE |= {"BesselPotentialSpace.toDistr", "TestFunction.toFun", "BoxIntegral.TaggedPrepartition.tag", "BoxIntegral.BoxAdditiveMap.toFun", "BoxIntegral.Box.withBotCoe"}
# JB61: Strict derivatives in implicit function systems, Bounds and basis vectors, Fredholm decompositions of operators.
READABLE |= {"ImplicitFunctionData.leftFun", "ImplicitFunctionData.rightFun", "ImplicitFunctionData.pt", "ContinuousLinearMap.NonlinearRightInverse.nnnorm", "SchauderBasis.RankOneDecomposition.e", "ContinuousLinearMap.FredholmPackage.decCodom", "ContinuousLinearMap.FredholmPackage.equiv", "FredholmDecomposition.X₁"}
# JB60: Tangent vectors and models with corners, Atlases before topologizing the source, Riemannian inner products.
READABLE |= {"TangentBundle", "ModelWithCorners.toPartialEquiv", "ChartedSpaceCore.atlas", "Bundle.ContMDiffRiemannianMetric", "Bundle.ContMDiffRiemannianMetric.inner"}
# JB59: Trivializations of projections, Pretrivialization atlases, Changes of fiber coordinates.
READABLE |= {"Bundle.Trivialization.toOpenPartialHomeomorph", "Bundle.Pretrivialization.toPartialEquiv", "VectorPrebundle.pretrivializationAtlas", "FiberPrebundle.pretrivializationAtlas", "FiberBundleCore.coordChange"}
# JB58: Restricted products, Cones over ordered semirings, Sequences in Hilbert spaces.
# JB53-57: the spaces themselves in addition to the projections.
READABLE |= {"Dilation", "EsakiaHom", "SpectralMap", "LocallyBoundedMap", "BoundedContinuousFunction", "LocallyConstant", "ContinuousMapZero", "CompactlySupportedContinuousMap", "TopologicalSpace.Closeds", "TopologicalSpace.Clopens", "TopologicalSpace.Compacts", "TopologicalSpace.NonemptyCompacts", "ContinuousLinearMapWOT", "ContinuousAlternatingMap", "ContinuousMultilinearMap", "ContinuousAlgEquiv", "ContDiffMapSupportedIn", "UniformEquiv", "DilationEquiv", "IsometryEquiv", "PseudoEpimorphism", "ContinuousMulEquiv", "ContinuousAddEquiv"}
READABLE |= {"RestrictedProduct", "ProperCone"}
# JB57: Isometric and dilation equivalences, Uniform equivalences and order, Homeomorphisms preserving an operation.
READABLE |= {"IsometryEquiv.toEquiv", "DilationEquiv.toEquiv", "UniformEquiv.toEquiv", "PseudoEpimorphism.toOrderHom", "ContinuousMulEquiv.toMulEquiv", "ContinuousAddEquiv.toAddEquiv"}
# JB56: Weak operator topology, Alternation and repeated arguments, Algebras with topologies, Differentiability and support.
READABLE |= {"ContinuousLinearMapWOT.toCLM", "ContinuousAlternatingMap.toContinuousMultilinearMap", "ContinuousMultilinearMap.toMultilinearMap", "ContinuousAlgEquiv.toAlgEquiv", "ContDiffMapSupportedIn.toFun"}
# JB55: Dilations and bornological maps, Spectral maps and Esakia morphisms.
READABLE |= {"Dilation.toFun", "SpectralMap.toFun", "LocallyBoundedMap.toFun", "EsakiaHom.toContinuousOrderHom"}
# JB54: Lattices of subsets, Hyperspaces of compact sets.
READABLE |= {"TopologicalSpace.Closeds.carrier", "TopologicalSpace.NonemptyCompacts.toCompacts"}
# JB53: Bounded continuous functions and local constancy, Support and preservation of zero.
READABLE |= {"BoundedContinuousFunction.toContinuousMap", "LocallyConstant.toFun", "CompactlySupportedContinuousMap.toContinuousMap", "ContinuousMapZero.toContinuousMap"}
# JB52: Bijections onto the empty type, Maps from propositions, Representatives of cardinalities.
READABLE |= {"Equiv.equivEmptyEquiv", "Fintype.cardEqZeroEquivEquivEmpty", "Equiv.falseArrowEquivPUnit", "Equiv.trueArrowEquiv", "Cardinal.outMkEquiv"}
# JB51: Reducedness and localization, Finite standard coverings, Properties of ring homomorphisms, Polynomial operations on Witt vectors.
READABLE |= {"LocalizationPreserves", "OfLocalizationMaximal", "RingHom.toMorphismProperty", "RingHom.OfLocalizationFiniteSpan", "RingHom.OfLocalizationFiniteSpanTarget", "RingHom.StableUnderCompositionWithLocalizationAway", "RingHom.HasStableEqualizers", "WittVector.IsPoly", "WittVector.IsPoly₂"}
# JB50: Functoriality after localization, Homotopy boundaries.
READABLE |= {"CategoryTheory.Functor.mapHomologicalComplexUpToQuasiIso", "CategoryTheory.Functor.mapHomologicalComplexUpToQuasiIsoFactors", "Homotopy.nullHomotopicMap'"}
# JB49: Tree arrows in free groupoids, Contraction to the root.
READABLE |= {"IsFreeGroupoid.SpanningTree.treeHom", "IsFreeGroupoid.SpanningTree.homOfPath", "IsFreeGroupoid.SpanningTree.loopOfHom", "IsFreeGroupoid.SpanningTree.functorOfMonoidHom"}
# JB48: Localization and separation, Components and postcomposition.
READABLE |= {"HomologicalComplexUpToQuasiIso.Q", "HomologicalComplexUpToQuasiIso.homologyFunctor", "Hausdorffification.of", "Hausdorffification.lift", "PresheafOfModulesOfCommRing.Derivation.postcomp", "PresheafOfModulesOfCommRing.Derivation'.app"}
# JB47: Brauer classes and separable closures, Cotangent spaces and localization, Extensions of domains.
READABLE |= {"CSA", "BrauerGroup", "SeparableClosure", "IsLocalRing.CotangentSpace", "LocalizedModule.Away", "LocalizedModule.AtPrime", "Ring.NormalClosure", "CyclotomicRing"}
# JB46: Mapping spaces and generators, Values and preorders.
READABLE |= {"CategoryTheory.SimplicialCategory", "IsFreeGroupoid.Generators", "MonoidWithZeroHom.ValueMonoid₀", "ValuativeRel.WithPreorder"}
# JB45: Morphisms in spectral sequences and spectral objects, Cohomological spectral sequences.
READABLE |= {"CategoryTheory.SpectralSequence.Hom", "CategoryTheory.Abelian.SpectralObject.Hom", "CategoryTheory.CohomologicalSpectralSequence", "CategoryTheory.CohomologicalSpectralSequenceNat", "CategoryTheory.CohomologicalSpectralSequenceFin", "CategoryTheory.E₂CohomologicalSpectralSequence", "CategoryTheory.E₂CohomologicalSpectralSequenceNat"}
# JB44: Localizations of complexes, Short exact sequences and degrees.
READABLE |= {"HasDerivedCategory", "HomologicalComplexUpToQuasiIso", "DerivedCategory.Bounded", "DerivedCategory.Minus", "CochainComplex.HomComplex.Triplet"}
# JB43: Affine tests for morphisms, Partial sections and simplices.
READABLE |= {"AlgebraicGeometry.affineAnd", "AlgebraicGeometry.sourceAffineLocally", "TopCat.partialSections", "SSet.prodStdSimplex.objEquiv"}
# JB42: Brown factorizations, Reedy structures.
READABLE |= {"HomotopicalAlgebra.CofibrantBrownFactorization", "HomotopicalAlgebra.FibrantBrownFactorization", "HomotopicalAlgebra.CofibrantBrownFactorization.mk'", "HomotopicalAlgebra.FibrantBrownFactorization.mk'", "HomotopicalAlgebra.ReedyStructure", "HomotopicalAlgebra.ReedyStructure.op"}
# JB41: Generators and relations, Horns and homotopy classes.
READABLE |= {"FreeSimplexQuiver.Hom", "FreeSimplexQuiver.homRel", "SimplexCategoryGenRel.faces", "SimplexCategoryGenRel.degeneracies", "SemiSimplexCategory.Hom", "SSet.innerHornInclusions", "SSet.OneTruncation₂.HoRel₂", "SSet.Truncated.HomotopyCategory₂.Hom"}
# JB40: Derivations of presheaves, Generators and local presentations.
READABLE |= {"PresheafOfModulesOfCommRing.Derivation", "PresheafOfModulesOfCommRing.Derivation'", "PresheafOfModulesOfCommRing.Derivation.Universal", "SheafOfModules.GeneratingSections.I", "SheafOfModules.LocalGeneratorsData.I", "SheafOfModules.QuasicoherentData.I"}
# JB39: Separated quotients and formal groups, Period rings and tilts.
READABLE |= {"Hausdorffification", "FormalGroup.Point", "BDeRhamPlus", "BDeRham", "Tilt", "Field.absoluteGaloisGroupAbelianization"}
# JB38: Hecke combinations and sieves, Extensions and completions.
READABLE |= {"HeckeCosetModule", "HeckeRing", "SelbergSieve", "NumberField.ComplexEmbedding.Extension", "RatFunc.CompletionAtInfty"}
# JB37: Dependent sums and products, Composition and pointwise quotients.
READABLE |= {"MvQPF.Comp", "MvQPF.Const", "MvQPF.Sigma", "MvQPF.Pi", "MvQPF.Quot1"}
# JB36: Quotient polynomial functors, Parameterized fixed points.
READABLE |= {"QPF.Fix", "QPF.Cofix", "MvQPF.Fix", "MvQPF.Cofix"}
# JB35: Finite approximations, Formal tree addresses, Multivariate coinductive trees.
READABLE |= {"PFunctor.Approx.CofixA", "PFunctor.Idx", "PFunctor.Approx.Path", "MvPFunctor.M", "MvPFunctor.M.Path"}
# JB34: Combinatorial lines, Restriction and empty quivers, Bases and coreflections.
READABLE |= {"Combinatorics.Line.AlmostMono", "Combinatorics.Line.ColorFocused", "Matroid.Matroidᵣ", "Filter.CountableFilterBasis", "Quiver.Empty", "DeltaGeneratedSpace.of"}
# JB33: measures, families, homology and directed paths.
READABLE |= {"AbstractMeasure", "SimpleGraph.LocallyFinite", "Bundle.Pullback", "TopPair.HomologyPretheory.Hom", "Configuration.Dual", "Quiver.Labelling", "Quiver.Path.BoundedPaths", "WideSubquiver.toType"}
# JB32: geometric and analytic carriers and their projections.
READABLE |= {"AlgebraicGeometry.Scheme.Over", "VectorBundleCore.Fiber", "AlgebraicGeometry.RingedSpace", "FiberBundleCore.Fiber", "RKHS.Add'.sumSpace", "Stoch", "TopologicalSpace.Opens.CompleteCopy", "RKHS.H₀", "GromovHausdorff.GHSpace.Rep", "RKHS.OfKernel", "VectorBundleCore.TotalSpace", "TopCat.coconePtOfCoconeForget", "TopCat.conePtOfConeForget", "Valued.ResidueField", "WithConstructibleTopology", "AlgebraicGeometry.Scheme.EllAdicCohomology", "TopCat.Sheaf.IsFlasque.Under", "TopologicalAbelianization", "AlgebraicGeometry.Scheme.Cover.Hom", "AlgebraicGeometry.Scheme.Modules.Hom", "FiberBundleCore.Base", "FiberBundleCore.Index", "TopCat.CWComplex", "TopCat.RelativeCWComplex", "VectorBundleCore.Base", "VectorBundleCore.Index"}
# JB31: product models, cosets, induced modules and row operations.
READABLE |= {"ModelPi", "TopCat.GlueData.MkCore.J", "HeckeCoset", "CuspOrbits", "AddGroupLieAlgebra", "Representation.IndV", "Matrix.vecHead", "Matrix.vecCons"}
# JB30: order types, lattice data, symmetric powers and dependent products.
READABLE |= {"OrderType", "WellOrderExtension", "CompositionSeries", "List.chains", "Prod.GameAdd", "Sym2.GameAdd", "Sym.Sym'", "LatticeCon", "CompleteDistribLattice.MinimalAxioms", "WellFoundedLT", "LinearOrder", "Ordering", "BitVec", "NFA.Path", "Array", "OrderBot", "OrderTop", "SemilatInfCat.X", "SemilatSupCat.X", "PartOrdEmb.Limits.CoconePt", "TypeVec.prod", "MvQPF.Prj", "SetM", "Squash", "Filter.Product", "Complementeds"}
# JB29: filters, rational completions, weak metrics and extended norms.
READABLE |= {"CFilter", "Filter.Realizer.σ", "CompareReals.Bourbakiℝ", "CompareReals.Q", "WithDiscreteTopology", "Order.Fill", "NonemptyChain", "Order.Ideal.PrimePair", "ClosureOperator.Closeds", "Set.FiniteExhaustion", "Setoid.Partitions", "Function.PullbackSelf", "SetRel.Hom", "TopologicalSpace.UpgradedIsCompletelyMetrizableSpace", "TopologicalSpace.UpgradedIsCompletelyPseudoMetrizableSpace", "WeakEMetricSpace", "WeakPseudoEMetricSpace", "HSpace", "ContinuousSqrt", "ContinuousENorm", "Bornology", "DenselyNormedField", "ESeminormedAddMonoid", "ESeminormedMonoid", "ESeminormedAddCommMonoid", "ESeminormedCommMonoid", "ENormedAddMonoid", "ENormedMonoid", "ENormedAddCommMonoid", "ENormedCommMonoid"}
# JB28: measure spaces, analytic structures and dependent morphisms.
READABLE |= {"SFinKer", "SFinKer.Hom", "MeasureTheory.NullMeasurableSpace", "MeasureTheory.MeasuredSets", "MeasureTheory.MeasureSpace", "MeasurableSet", "UpgradedStandardBorel", "Nonneg", "Module.End.Eigenvalues", "AbsConvexOpenSets", "Specializes", "Topology.CWComplex.cell", "SemiNormedGrp.Hom", "SemiNormedGrp.carrier", "SemiNormedGrp₁.carrier", "ContinuousGeneratedByCat.carrier", "ContinuousGeneratedByCat.Hom", "UniformSpaceCat.Hom", "UniformSpaceCat.carrier", "MulRingSeminorm", "NonarchAddGroupNorm", "NonarchAddGroupSeminorm", "BesselPotentialSpace", "PreInnerProductSpace.Core", "InnerProductSpace.Core", "ImplicitFunctionData", "HilbertSpace", "RKHS"}
# JB27: scheme covers, sheaves of modules, coordinates and smooth spaces.
READABLE |= {"SheafOfModules.LocalGeneratorsData", "PresheafOfModules.sections", "PresheafOfModules.ModuleColimit", "SheafOfModules.Submodule", "PresheafOfModules.Sheafify.SMulCandidate", "ModelWithCorners.MfldCat.Hom", "AlgebraicGeometry.AlgebraicCycle", "AlgebraicGeometry.Scheme.Cover.LocallyDirected", "AlgebraicGeometry.Scheme.Cover.Over", "AlgebraicGeometry.Etale", "AlgebraicGeometry.ValuativeCommSq", "PresheafOfModules.Hom", "SheafOfModules.Hom", "TopCat.Presheaf.EtaleSpace", "WeierstrassCurve.Jacobian.PointClass", "WeierstrassCurve.Projective.PointClass", "WeierstrassCurve.Affine.FunctionField", "PointedCone.Face", "EuclideanQuadrant", "Bundle.RiemannianBundle", "ChartedSpace", "ContMDiffAddMonoidMorphism", "ContMDiffMonoidMorphism", "ConvexBody", "Manifold.LocalPresentationAt"}
# JB26: quivers, adjacency, valued constraints and incidence structures.
READABLE |= {"CategoryTheory.ReflPrefunctor", "CategoryTheory.Cat.FreeRefl", "CategoryTheory.ReflQuiver", "Quiver.FreeGroupoid", "Quiver.SchreierGraph", "Quiver.Costar", "Quiver.Star", "Quiver.PathStar", "Quiver.Push", "Quiver.Total", "Quiver.StronglyConnectedComponent", "Quiver.WeaklyConnectedComponent", "Quiver.Arborescence", "Quiver.HasInvolutiveReverse", "Quiver.HasReverse", "Quiver.PushQuiver", "SimpleGraph.Adj", "SimpleGraph.TopEdgeLabeling", "SimpleGraph.FinsubgraphHom", "FractionalOperation", "ValuedCSP", "ValuedCSP.Instance", "ValuedCSP.Term", "PairReduction.logSizeBallStruct", "Numbering", "Configuration.HasLines", "Configuration.HasPoints", "Configuration.ProjectivePlane"}
# JB25: number fields, topological groups and metric constructions.
READABLE |= {"NumberField.mixedEmbedding.realMixedSpace", "NumberField.mixedEmbedding.index", "NumberField.mixedEmbedding.euclidean.mixedSpace", "NumberField.mixedEmbedding.polarSpace", "NumberField.IdeleGroup", "NumberField.InfiniteAdeleRing", "NumberField.AdeleRing", "NumberField.IdeleClassGroup", "PadicSeq", "PadicComplex", "LucasLehmer.X", "AddChar.PrimitiveAddChar", "PontryaginDual", "ClosedSubgroup", "ClosedAddSubgroup", "ProfiniteGrp.Hom", "ProfiniteAddGrp.Hom", "WithTopology", "UniformSpace", "ClopenUpperSet", "Locale.PT", "PreStoneCech", "CofiniteTopology", "GromovHausdorff.AuxGluingStruct", "GromovHausdorff.OptimalGHCoupling", "Metric.GlueSpace", "Metric.InductiveLimit", "Besicovitch.SatelliteConfig"}
# JB24: scheme diagrams, local sections, uniformities and configurations.
READABLE |= {"AlgebraicGeometry.ExistsHomHomCompEqCompAux", "AlgebraicGeometry.Scheme.Cover.ColimitGluingData", "TopCat.Presheaf.stalk", "AlgebraicGeometry.StructureSheaf.Localizations", "AlgebraicGeometry.Scheme.Cover.RelativeGluingData", "TopCat.Presheaf.SubmonoidPresheaf", "AlgebraicGeometry.Scheme.CanonicallyOver", "AlgebraicGeometry.Scheme.PresheafOfModules", "TopCat.GlueData.MkCore", "TopologicalSpace", "FiberBundleCore.TotalSpace", "ModelWithCorners.MfldCat.carrier", "MeasureTheory.JordanDecomposition", "MeasureTheory.LevyProkhorov", "SymbolicDynamics.FullShift.Subshift", "SymbolicDynamics.FullShift.MulSubshift", "ShrinkingLemma.PartialRefinement", "UniformSpace.Core", "Metric.PiNatEmbed"}
# JB23: real operator theory and complex coordinate algebras.
READABLE |= {"WithCStarModule", "PositiveContinuousLinearMap", "DoubleCentralizer", "PositiveLinearMap.PreGNS", "PositiveLinearMap.GNS", "Convexity.ConvexSpace.AffineMap", "AddGroupNorm", "WeakBilin", "ContinuousLinearMap.FredholmPackage", "ContinuousLinearMap.NonlinearRightInverse", "FredholmDecomposition", "GeneralSchauderBasis", "SchauderBasis.RankOneDecomposition", "VonNeumannAlgebra", "CompletelyPositiveMap", "ODE.FunSpace", "ModuleFilterBasis", "GroupNorm"}
# JB22: simplicial splittings, truncations, pairings and paths.
READABLE |= {"CategoryTheory.SimplicialObject.Splitting.IndexSet", "CategoryTheory.SimplicialObject.Truncated", "CategoryTheory.CosimplicialObject.Truncated", "AlgebraicTopology.DoldKan.MorphComponents", "SSet.Subcomplex.PairingCore.ι", "SSet.relativeCellComplexOfMono.Cell", "SSet.prodStdSimplex.pairingCore.Type₁", "SSet.Subcomplex.Pairing.WeakRankFunction", "SSet.Subcomplex.PairingCore.RankFunction", "SSet.Subcomplex.PairingCore.WeakRankFunction", "SSet.Truncated.HomotopyCategory₂", "SSet.Augmented", "SSet.PtSimplex.RelStruct₀", "CategoryTheory.SimplicialThickening", "CategoryTheory.SimplicialObject.Split.Hom", "CategoryTheory.SimplicialThickening.Path", "SSet.Truncated.Path₁", "SSet.QCat", "HomotopyGroup.Pi"}
# JB21: Euclidean models, real line bundles, and plots.
READABLE |= {"CovariantDerivative", "SingularManifold", "VectorPrebundle", "PartialDiffeomorph", "SmoothBumpFunction", "SmoothBumpCovering", "PointedContMDiffMap", "LeftInvariantDerivation", "EuclideanHalfSpace", "Bundle.ContinuousRiemannianMetric", "ContMDiffSection", "FiberBundleCore", "FiberPrebundle", "ChartedSpaceCore", "Pregroupoid", "DiffeologicalSpace", "ModelWithCorners.MfldCat", "ContDiffBumpBase", "DiffeologicalSpace.CorePlotsOn"}
# JB20: complexes of abelian groups, homotopies, and gluing over commutative rings.
READABLE |= {"HomotopyCategory.Plus", "CochainComplex.ConnectData", "HomologicalComplex.Hom",
             "CochainComplex.HomComplex.CohomologyClass", "TopPair.HomologyPretheory",
             "TopPair.Homotopy", "TopCat.Homotopy", "TopCat.Hom", "SSet.Homotopy",
             "SemiSimplexCategory", "FreeSimplexQuiver", "LightDiagram'", "TopCat.GlueData",
             "AlgebraicGeometry.PresheafedSpace.GlueData", "AlgebraicGeometry.SheafedSpace.GlueData",
             "AlgebraicGeometry.LocallyRingedSpace.GlueData",
             "AlgebraicGeometry.PresheafedSpace.Hom", "AlgebraicGeometry.LocallyRingedSpace.Hom"}
# JB19: order topologies, generated spaces, paths, and maps.
READABLE |= {"Topology.WithScott", "Topology.WithLawson", "Topology.WithLower",
             "Topology.WithUpper", "Topology.WithGeneratedByTopology", "Specialization",
             "WeakSpace", "LightDiagram", "Urysohns.CU", "TopologicalSpace.OpenNhdsOf",
             "LoopSpace", "TopCat.Path", "ZerothHomotopy", "HomotopyGroup"}
DEVICES["map"] += " ContinuousOpenMap ContinuousOrderHom CompactConvergenceCLM"
# JB18: the affine Zariski, étale, affine étale and pro-étale sites,
# atlases by open immersions of spectra, pullback triples and module sheaves.
READABLE |= {"AlgebraicGeometry.AffineScheme", "AlgebraicGeometry.Scheme.AffineZariskiSite",
             "AlgebraicGeometry.Scheme.Etale", "AlgebraicGeometry.Scheme.AffineEtale",
             "AlgebraicGeometry.Scheme.ProEt", "AlgebraicGeometry.Scheme.AffineCover",
             "AlgebraicGeometry.Scheme.AffineCover.I₀", "AlgebraicGeometry.Scheme.Pullback.Triplet",
             "SheafOfModules.GeneratingSections", "SheafOfModules.Presentation",
             "SheafOfModules.sections", "SheafOfModules.QuasicoherentData", "CommAlgCat.FiniteEtale"}
# JB17: truncation, Segal structures, simplicial pairs and pointed simplices.
READABLE |= {"SimplexCategory.Truncated", "SimplexCategory.Hom", "SSet.StrictSegal",
             "SSet.Truncated.StrictSegal", "SSet.StrictSegalCore", "SSet.OneTruncation₂",
             "SSet.HomotopyCategory", "SSet.PtSimplex", "SSet.PtSimplex.MulStruct",
             "SSet.PtSimplex.RelStruct", "SSet.RelativeMorphism",
             "SSet.RelativeMorphism.Homotopy", "SSet.RelativeMorphism.HomotopyClass"}
# JB16: simplicial pairings with natural ranks, paths and composition
# triangles, including their two-truncated versions.
READABLE |= {"SSet.Subcomplex.N", "SSet.Subcomplex.Pairing", "SSet.Subcomplex.PairingCore",
             "SSet.Subcomplex.Pairing.RankFunction", "SSet.Subcomplex.Pairing.RankFunction.Cell",
             "SSet.Path", "SSet.Edge.CompStruct", "SSet.Edge.InvStruct", "SSet.Truncated.Edge",
             "SSet.Truncated.Edge.CompStruct", "SSet.Truncated.HomotopyCategory", "SSet.Truncated.Path"}
# JB15: geometry, real line bundle charts, subordinate opens, graph paths,
# homotopies through injective maps, completion points, and metric balls.
READABLE |= {"Affine.Simplex.PointsWithCircumcenterIndex", "VectorBundleCore",
             "TopCat.Presheaf.SheafCondition.OpensLeCover", "TopologicalSpace.CompactOpens",
             "SimpleGraph.Path", "ContinuousMap.HomotopyWith", "AbstractCompletion.space",
             "Metric.Snowflaking", "Besicovitch.BallPackage", "Besicovitch.TauPackage"}
DEVICES["map"] += " SimpleGraph.UnitDistEmbedding"
# JD: categories built from a category or a set, and gluing data as a sort (`$P\in\mathrm{Center}(C)$`, `$X\in\mathrm{Disc}(I)$`,
# `Let $D$ be a gluing datum in $C$.`; batch JD2)
READABLE |= {"CategoryTheory.Center", "CategoryTheory.FreeMonoidalCategory",
             "CategoryTheory.Discrete", "CategoryTheory.GlueData"}
# (a subobject classifier is its morphism `true`)
DEVICES["arrow"] += " CategoryTheory.Subobject.Classifier"
# JD: end (batch JD2)
# JD: more categories built from a category or a set (`$M\in\mathrm{Monad}(C)$`, `$P\in\mathrm{Sk}(C)$`, …), and data of
# category theory that an article says of its functors and morphisms (batch JD3)
READABLE |= {"CategoryTheory.Monad", "CategoryTheory.Skeleton", "CategoryTheory.InjectiveObject", "CategoryTheory.Subterminals",
             "CategoryTheory.Decomposed", "CategoryTheory.Preadditive.RightFreyd", "CategoryTheory.Codiscrete",
             "CategoryTheory.CommComon", "CategoryTheory.Hopf", "CategoryTheory.RingObjCat", "CategoryTheory.CommRingObjCat"}
for _d, _hs in {
    # (a cone, a bicone with its universal property: its morphisms are a limit, a colimit, a biproduct)
    "legs": """CategoryTheory.Limits.LimitCone CategoryTheory.Limits.ColimitCocone CategoryTheory.Limits.LimitBicone
        CategoryTheory.Limits.BinaryBiproductData CategoryTheory.Limits.BinaryBicone.IsBilimit
        CategoryTheory.Limits.Bicone.IsBilimit""",
    # (data that say no more than a property of a functor or a morphism: `$F$ is fully faithful`, `representable`,
    # `a split epimorphism`, `a regular monomorphism`, `an effective epimorphism`)
    "property": """CategoryTheory.Functor.FullyFaithful CategoryTheory.Functor.RepresentableBy
        CategoryTheory.Functor.CorepresentableBy CategoryTheory.SplitEpi CategoryTheory.SplitMono CategoryTheory.RegularEpi
        CategoryTheory.RegularMono CategoryTheory.EffectiveEpiStruct CategoryTheory.IsoCat""",
    # (a category with a universal property: `$\alpha$ exhibits $K$ as the comma category of $F$ and $G$ with the
    # projections $P$ and $Q$`, `as the categorical pullback …`, `$J$ exhibits $K$ as the fibre of $p$ over $b$`, `as the
    # full subcategory on $A$`)
    "universal property": """CategoryTheory.Comma CategoryTheory.Limits.CategoricalPullback
        CategoryTheory.Limits.CategoricalPullback.CatCommSqOver CategoryTheory.Functor.Fiber
        CategoryTheory.Functor.EssImageSubcategory CategoryTheory.Functor.PartialLeftAdjointSource
        CategoryTheory.Functor.PartialRightAdjointSource""",
    # (a retract by its two morphisms, `$X$ is a retract of $Y$`; a filtration by its natural transformation; an adjoint
    # triple by its functors; an element of the centre as a natural transformation of the identity functor; a connected
    # component by an object in it)
    "data of morphisms": """CategoryTheory.Retract CategoryTheory.RetractArrow CategoryTheory.Filtration
        CategoryTheory.Adjunction.Triple CategoryTheory.CatCenter CategoryTheory.ConnectedComponents""",
}.items():
    DEVICES[_d] = (DEVICES[_d] + " " + _hs) if _d in DEVICES else _hs
# JD: end (batch JD3)
# JD: categories built from a category with a functor or an object (`$P\in\mathrm{StructuredArrow}(X,F)$`, `$\mathrm{Join}(C,D)$`,
# `$\mathrm{EM}(T)$`, `$\mathrm{CoEM}(T)$`, `$\mathrm{Alg}(F)$`, `$\mathrm{Coalg}(F)$`, `$\mathrm{El}(F)$`, `$\mathrm{Mono}(X)$`), and sorts for
# `Let $T$ be a monad on $C$.`, `a comonad on $C$`, `a chain of composable morphisms in $C$`, `a subfunctor of $F$` (batch JD4)
READABLE |= {"CategoryTheory.StructuredArrow", "CategoryTheory.CostructuredArrow", "CategoryTheory.Join", "CategoryTheory.Comonad",
             "CategoryTheory.Monad.Algebra", "CategoryTheory.Comonad.Coalgebra", "CategoryTheory.Endofunctor.Algebra",
             "CategoryTheory.Endofunctor.Coalgebra", "CategoryTheory.Functor.Elements", "CategoryTheory.MonoOver",
             "CategoryTheory.ComposableArrows", "CategoryTheory.Subfunctor"}
# JD: end (batch JD4)
# The lower and upper adjoints determine the choice function by choice_eq.
DEVICES["adjoint pair"] = "GaloisInsertion GaloisCoinsertion"
# JC, checkpoint 4: the categories of ordered sets, of pointed sets, of relations and of locales; walks, compositions, integer
# partitions, directed paths, chains, germs, terms, sentences and Turing machines (with their indices, as sorts of the vocabulary)
READABLE |= {"Preord", "PartOrd", "LinOrd", "Lat", "DistLat", "BddOrd", "BddLat", "BddDistLat", "BoolAlg", "HeytAlg", "Frm",
             "CompleteLat", "SemilatSupCat", "SemilatInfCat", "FinPartOrd", "FinBddDistLat", "FinBoolAlg", "NonemptyFinLinOrd",
             "PartOrdEmb", "ωCPO", "Pointed", "Bipointed", "PartialFun", "CategoryTheory.RelCat",
             "SimpleGraph.Walk", "SimpleGraph.ConnectedComponent", "Composition", "Nat.Partition", "Quiver.Path", "RelSeries",
             "Filter.Germ", "FirstOrder.Language.Term", "FirstOrder.Language.Sentence", "Turing.TM0.Machine"}
DEVICES["arrow"] += """ Preord.Hom PartOrd.Hom LinOrd.Hom Lat.Hom DistLat.Hom BddOrd.Hom BddLat.Hom BddDistLat.Hom BoolAlg.Hom
    HeytAlg.Hom Frm.Hom CompleteLat.Hom SemilatSupCat.Hom SemilatInfCat.Hom PartOrdEmb.Hom Pointed.Hom Bipointed.Hom"""
# JC, checkpoint 3: partial bijections, Dedekind cuts, hypergraphs, digraphs, edge labelings, context-free rules, codes of partial
# recursive functions, incidence algebras, antisymmetrizations and strict chains as sorts
READABLE |= {"PEquiv", "DedekindCut", "Hypergraph", "Digraph", "SimpleGraph.EdgeLabeling", "ContextFreeRule", "Nat.Partrec.Code",
             "IncidenceAlgebra", "Antisymmetrization", "LTSeries"}
for _d, _hs in {
    # (a partition, a filter basis: the set of its sets, `$\mathcal{C}$ is a partition of $A$`; an indexed one is a family)
    # GapFamilies33 represents each compatible basis by its sets, retaining
    # the group or ring axioms in the predicate on that family.
    "sets of subsets": "Partition FilterBasis GroupFilterBasis AddGroupFilterBasis RingFilterBasis SimpleGraph.Partition Finpartition",
    "family": "IndexedPartition",
    # (a subset with the property; a component outside a set is the set of its vertices)
    "subset": "BooleanSubalgebra Sublocale Order.PFilter Interval NonemptyInterval SimpleGraph.ComponentCompl",
    # (a nucleus, a lower adjoint, a proper coloring: the map with the property)
    "map": "Nucleus LowerAdjoint SimpleGraph.Coloring",
    # (a formal concept: its two subsets)
    "pair of subsets": "Concept",
    # (a grammar: the set of its rules; its strings of symbols are a sort, `a sentential form`)
    "set of rules": "ContextFreeGrammar ContextFreeGrammar.NT Symbol",
}.items():
    DEVICES[_d] = (DEVICES.get(_d, "") + " " + _hs).strip()
# JC: end (checkpoint 3)
# Extending maps out of finite profinite spaces
# Project directly from the model.
# Comparing extensions on light profinite spaces
# Project directly from the model.
# Comparing extensions on profinite spaces
# Project directly from the model.
# Finite sections on light profinite spaces
# Project directly from the model.
# Finite sections on profinite spaces
# Project directly from the model.
# Products counted with repetition
# Project directly from the model.
# Dependent records and fibre counts
# Project directly from the model.
# Row decomposition of a finite count table
# Project directly from the model.
# Initial coordinates of sparse vectors
# Project directly from the model.
# Multiplicity functions and multiset enumerations
# Project directly from the model.
# Positions in finite enumerations
# Project directly from the model.
# Updates to lists of dependent pairs
# Project directly from the model.
# Singleton fibres and redundant indices
# Project directly from the model.
# Relations as families of sections
# Project directly from the model.
# Fibres partition their domain
# Project directly from the model.
# Changing indices in dependent sums
# Project directly from the model.
# Restricting the index of a family
# Project directly from the model.
# Rearranging indexed pairs
# Project directly from the model.
# Transport across equivalent predicates
# Project directly from the model.
# Coding tape symbols
# Project directly from the model.
# Endomorphisms and scalar actions
# Project directly from the model.
# Observations of lazy lists
# Project directly from the model.
# Exact values of decimal measurements
# Project directly from the model.
# Successive quotients by a regular sequence
# Project directly from the model.
# Extracting a witness from double negation
# Project directly from the model.
# Transport across equivalent propositions
# Project directly from the model.
# Pairs of multisets of equal size
# Project directly from the model.
# Local generators and relations
# Project directly from the model.
# Empty carriers and bijections
# Project directly from the model.
# Distances from limit stages
# Project directly from the model.
# Recurrences with a prescribed past
# Project directly from the model.
# Point pairs under a diffeomorphism
# Project directly from the model.
# Chart domains and changes of coordinates
# Project directly from the model.
# Local weights in a smooth partition
# Project directly from the model.
# Open domains and the D-topology
# Project directly from the model.
# Finite enumerations up to existence
# Project directly from the model.
# Endpoints of a partially ordered set
# Project directly from the model.
# Cardinality alternatives for inhabited sets
# Project directly from the model.
# Choosing images in a Galois connection
# Project directly from the model.
# Sizes of ordinal notations
# Project directly from the model.
# Counting by adjoining one element
# Project directly from the model.
# Comparison rules and their reducts
# Project directly from the model.
# Extending weights on primes
# Project directly from the model.
# Hamming weight and significant bits
# Project directly from the model.
# Reachability in two steps
# Project directly from the model.
# Erasing a tape ray
# Project directly from the model.
# Denominators of rational balls
# Project directly from the model.
# Contravariance of global sections
# Project directly from the model.
# Pieces of a gluing datum
# Project directly from the model.
# Points of spaces with a structure sheaf
# Project directly from the model.
# Choosing a chart through a point
# Project directly from the model.
# Negation in adic cohomology
# Project directly from the model.
# The universal maps on a cover
# Project directly from the model.
# Refinements over a scheme limit
# Project directly from the model.
# Properties over affine targets
# Project directly from the model.
# Two composites of a valuative square
# Project directly from the model.
# Images of points in a pullback
# Project directly from the model.
# Zero loci on affine opens
# Project directly from the model.
# Gluing indices and affine charts
# Project directly from the model.
# Root data, splitting classes and defining relations.
READABLE |= {"RootDatum", "GroupExtension.ConjClasses", "AddGroupExtension.AddConjClasses"}
# Lie algebras from Cartan matrices.
READABLE |= {"CartanMatrix.aₙ", "CartanMatrix.bₙ", "CartanMatrix.cₙ", "CartanMatrix.dₙ", "LieAlgebra.e₆", "LieAlgebra.e₇", "LieAlgebra.e₈", "LieAlgebra.f₄", "LieAlgebra.g₂"}
# Coordinates of field embeddings.
READABLE |= {"Field.Emb.Cardinal.factor"}
# Opposite addition and product presentations.
READABLE |= {"PreOpposite", "AddCommGrpMax", "LinearAlgebra.FreeProduct.asPowers"}
# Isometries, quotients and recurrence coefficients.
READABLE |= {"CharacterModule.int"}
# Congruence classes, words and quandles.
READABLE |= {"Quandle.Dihedral"}
# Presentations, products and localization.
READABLE |= {"Matrix.ToLieAlgebra", "DihedralGroup.Product"}
# Blocks and transversals.
READABLE |= {"MulAction.BlockMem", "AddAction.BlockMem", "Subgroup.RightTransversal", "AddSubgroup.RightTransversal", "Subgroup.QuotientDiff"}
# Coordinate classes of points
# Project directly from the model.
# Parameters of a Weierstrass change of variables
# Project directly from the model.
# Dense open domains of partial maps
# Project directly from the model.
# The graph with no vertices
# Project directly from the model.
# Components before deletion
# Project directly from the model.
# Two-colorings of edges
# Project directly from the model.
# Sums over cells of a Young diagram
# Project directly from the model.
# Finite-measure covers
# Project directly from the model.
# Events and their complements
# Project directly from the model.
# Mass of a finite measure
# Project directly from the model.
# The final ball of a satellite configuration
# Project directly from the model.
# Variables and diagonal costs
# Project directly from the model.
# Variable positions in words
# Project directly from the model.
# Incident vertices
# Project directly from the model.
# Related pairs and converse relations
READABLE |= {"TypeCat.ROfRel"}
# Symmetries and positions of tiles
# Project directly from the model.
# Parameters of a bounding sieve
# Project directly from the model.
# Components of a functional equation
# Project directly from the model.
# Counting steps, cells and cuts
# Project directly from the model.
# Forgetting tags on a box prepartition
READABLE |= {"BoxIntegral.Prepartition"}
# Forgetting structure from invertible self-maps
# Project the underlying equivalences of the two kinds of self-map.
# Evaluating a kernel at a marked point
# Project the measure and its underlying outer mass function.
# Real numbers and the Cauchy completion of the rationals
# Project the underlying class of a real number.
# Finite support evidence for dependent families
# Project the support evidence into the explicit presentation.
# Lengths of stacks at initialization
# Test the stack index with the machine's supplied decision procedure.
# Counting sets meeting a basic neighborhood
# Project the finite enumeration supplied by a local finiteness witness.
# Elements of erased types
# Project the recovered type of an erased carrier.
# Embeddings in a language with new constants
# Project the expanded target for a self-embedding with parameters.
# Sections over disjoint unions and maps onto their ranges
# The two equivalences are used directly on the displayed families.
# Internal state in a machine translation
READABLE |= {"Turing.TM1to0.Λ'"}
# Components of context-free rules
# Project the complete right-hand side from an existing rule.
# Time bounds for multistack output witnesses
READABLE |= {"Turing.TM2Outputs", "Turing.TM2OutputsInTime"}
# Representatives of indexed partition blocks
# Project the block index and representative of the given partition.
# Refining members of an indexed filter base
# Project the distinguished index and refinement of an indexed filter base.
# Refinement at an intersection of basis elements
READABLE |= {"Ctop"}
# Initial and accepting state set of automata
# Project the transition, initial states and accepting state set of each existing automaton.
# Operations on the standard machine alphabet
READABLE |= {"Computability.Γ'"}
# Homotopies between self-maps
# Homotopies between self-maps, with endpoint projections.
# The underlying structure of a model
# Project the carrier and interpretation from the underlying model.
# Marked points of partial automorphisms
# Project the codomain, its carrier and the equivalence itself.
# Printing comparison signs
# Project the printed glyph of an existing comparison sign.
# Streams generated by state transitions
READABLE |= {"StateM"}
# Maps between real coordinate algebras
# Specialized coordinate maps only. The projection declarations are reached directly.
# Forgetting part of a monoid endomorphism
READABLE |= {"AddMonoid.End"}
# Multiplicity-free multisets
READABLE |= {"Finset"}
# Transport of marked elements along equivalences
# Each inverse function is used only at an element of its target.
# Erased values and defined partial values
READABLE |= {"Erased"}
# Letter counts and internal machine states
# The initial state and input alphabet are projected by the model.
# Arities of elementary language symbols
READABLE |= {"FirstOrder.Language.orderRel", "FirstOrder.Language.graphRel", "FirstOrder.Language.constantsOnFunc"}
# Control and memory in machine configurations
# Configuration projections are reached by both record operations.
# Rays of a Turing tape
# Projections of the two rays are exposed directly.
# Thresholds of divide and conquer recurrences
READABLE |= {"AkraBazziRecurrence"}
# Echelon decompositions and field completions.
READABLE |= {"Echelon.Decomposition", "RatFunc.CompletionAtInfty"}
# Formal derivations and Lie generators.
READABLE |= {"Rack.PreEnvelGroupRel'"}
# Order gradings and finite intervals.
READABLE |= {"SuccOrder", "PredOrder", "SuccAddOrder", "PredSubOrder", "GradeOrder", "GradeMaxOrder", "GradeMinOrder", "GradeBoundedOrder", "LocallyFiniteOrder", "LocallyFiniteOrderBot", "LocallyFiniteOrderTop"}
# Residuation and Kleene operations.
READABLE |= {"GeneralizedHeytingAlgebra", "GeneralizedCoheytingAlgebra", "GeneralizedBooleanAlgebra", "IdemCommSemiring", "IdemSemiring", "KStar", "KleeneAlgebra", "HImp", "HNot", "Compl"}
# Graded elements and actions.
READABLE |= {"GradedMonoid", "GradedMonoid.GOne", "GradedMonoid.GMul", "GradedMonoid.GCommMonoid", "GradedMonoid.GMonoid", "GradedMonoid.GMulAction", "GradedMonoid.GSMul", "GradedRing", "GradedLieAlgebra"}
# Comultiplications and antipodes.
READABLE |= {"CoalgebraStruct", "Coalgebra", "Bialgebra", "HopfAlgebraStruct", "HopfAlgebra", "GCDMonoid"}
# Lie structures and compatible scalar actions.
READABLE |= {"LeftPreLieRing", "LeftPreLieAlgebra", "LieRing", "LieAlgebra", "LieRingModule", "LieAdmissibleRing", "LieAdmissibleAlgebra"}
# Pre-Lie structures and chosen operations.
READABLE |= {"RightPreLieAlgebra", "RightPreLieRing", "DivisibleBy", "RootableBy", "BinomialRing", "VAdd", "VSub", "SDiv", "Bracket"}
# Units and distinguished points.
READABLE |= {"MulOneClass", "AddZeroClass", "MulZeroClass", "MulZeroOneClass", "NegZeroClass", "InvOneClass", "DivInvMonoid", "DivInvOneMonoid", "SubNegMonoid", "SubNegZeroMonoid"}
# Involutions and normalization.
READABLE |= {"Star", "StarMul", "StarAddMonoid", "StarRing", "BooleanRing", "Differential", "NormalizationMonoid", "NormalizedGCDMonoid", "StrongNormalizationMonoid", "StrongNormalizedGCDMonoid"}
# Actions on a fixed set.
READABLE |= {"SemigroupAction", "AddSemigroupAction", "AddDistribAddAction", "MulActionWithZero", "MulDistribMulAction", "MulSemiringAction", "SMulWithZero", "SMulZeroClass", "DistribSMul", "Torsor", "AddTorsor"}
# Circular comparisons and self-distributive laws.
READABLE |= {"CircularOrder", "CircularPartialOrder", "CircularPreorder", "Rack", "Quandle", "UnitalShelf", "Shelf", "Btw", "SBtw", "BoundedOrder"}
# Implications and differences in chosen lattices.
READABLE |= {"BooleanAlgebra", "HeytingAlgebra", "CoheytingAlgebra", "BiheytingAlgebra", "Order.Frame", "Order.Coframe", "CompleteBooleanAlgebra", "CompleteAtomicBooleanAlgebra"}
# Meets and joins for a chosen lattice.
READABLE |= {"Lattice", "DistribLattice", "SemilatticeInf", "SemilatticeSup", "CompleteLattice", "CompleteLinearOrder", "ConditionallyCompleteLattice", "ConditionallyCompleteLinearOrder", "ConditionallyCompleteLinearOrderBot", "CompleteDistribLattice", "CompletelyDistribLattice"}
# Order structures on a set.
READABLE |= {"Preorder", "PartialOrder", "ConditionallyCompletePartialOrder", "ConditionallyCompletePartialOrderSup", "ConditionallyCompletePartialOrderInf", "CompletePartialOrder", "ChainCompletePartialOrder", "OmegaCompletePartialOrder", "CompleteSemilatticeSup", "CompleteSemilatticeInf"}
# Semigroup and magma structures.
READABLE |= {"Semigroup", "CommSemigroup", "LeftCancelSemigroup", "RightCancelSemigroup", "SemigroupWithZero", "AddSemigroup", "AddCommSemigroup", "AddLeftCancelSemigroup", "AddRightCancelSemigroup", "CommMagma", "AddCommMagma"}
# Nonunital structures on a set.
READABLE |= {"NonUnitalRing", "NonUnitalSemiring", "NonUnitalCommRing", "NonUnitalCommSemiring", "NonUnitalNonAssocRing", "NonUnitalNonAssocSemiring", "NonUnitalNonAssocCommRing", "NonUnitalNonAssocCommSemiring"}
# Additive structures on a set.
READABLE |= {"AddMonoid", "AddCommMonoid", "AddLeftCancelMonoid", "AddRightCancelMonoid", "AddCancelMonoid", "AddCancelCommMonoid", "AddMonoidWithOne", "AddCommMonoidWithOne", "AddGroupWithOne", "AddCommGroupWithOne", "SubtractionMonoid", "SubtractionCommMonoid"}
# Separating the last component of a type vector
READABLE |= {"TypeVec.last", "TypeVec.Curry"}
# The tape of a simulated configuration
READABLE |= {"Turing.TM0to1.Λ'"}
# Start symbols and left sides of rules
READABLE |= {"ContextFreeGrammar.NT"}
# Single-tape simulation of a stack machine
READABLE |= {"Turing.TM2to1.Λ'", "Turing.TM2to1.Γ'", "Turing.FinTM2.Stmt"}
# Time bounds for machines on encoded inputs
READABLE |= {"Turing.TM2ComputableInTime", "Turing.TM2ComputableInPolyTime", "Turing.TM2Computable"}
# Testing paired inputs and outputs
# Each partial map is tested for a specified value.
# Inverting at a point of the target
# Partial inverses are applied only on the target.
# Dependent families with finite support
# The existing DFinsupp device remains available.
# Listing the support of a family
# Finsupp and Finset already have carriers.
# Choosing a cluster point
READABLE |= {"Compact.Realizer"}
# Quotients of type families
READABLE |= {"MvQPF.Quot1"}
# Elementary submodels and transport
READABLE |= {"FirstOrder.Language.Theory.ModelType.Carrier"}
# Combining comparison signs
READABLE |= {"Mathlib.Ineq"}
# Step counts of a partial transition
READABLE |= {"StateTransition.EvalsTo", "StateTransition.EvalsToInTime"}
# Representing coinductive fixed points
READABLE |= {"MvQPF.Cofix"}
# Inductive fixed points with parameters
READABLE |= {"MvQPF.Fix"}
# Substituting constant type families
READABLE |= {"MvQPF.Comp", "MvQPF.Const"}
# Dependent sums and products of type families
READABLE |= {"MvQPF.Pi", "MvQPF.Sigma"}
# Witnesses for local finiteness
READABLE |= {"LocallyFinite.Realizer"}
# Unfolding a coalgebra
READABLE |= {"QPF.Cofix"}
# Inductive fixed points of quotients of polynomial functors
READABLE |= {"QPF.Fix"}
# Polynomial representations of projections
READABLE |= {"MvQPF.Prj"}
# Nondeterministic choices
READABLE |= {"SetM"}
# Ordered exponents
READABLE |= {"MonomialOrder.syn"}
# Stack updates
READABLE |= {"Turing.TM2to1.StAct"}
# Halting a list machine
READABLE |= {"Turing.ToPartrec.Cfg"}
# Paths in nondeterministic automata
READABLE |= {"NFA.Path"}
# Input and output alphabets of stack machines
READABLE |= {"Turing.FinTM2.Cfg", "Turing.FinTM2.Γ", "Turing.TM2ComputableAux"}
# Direct limits of first-order structures
READABLE |= {"FirstOrder.Language.Structure.Sigma", "FirstOrder.Language.DirectLimit"}
# Single-tape configurations
READABLE |= {"Turing.TM0.Cfg"}
# Maps of alphabets with blanks
READABLE |= {"Turing.PointedMap"}
# Binary machine control
READABLE |= {"Bool", "Turing.TM1to1.Λ'"}
# Relabelling polynomial functor values
READABLE |= {"PFunctor.Obj"}
# Dyadic rationals
READABLE |= {"Dyadic"}
# Partial isomorphisms of structures
READABLE |= {"FirstOrder.Language.FGEquiv", "FirstOrder.Language.PartialEquiv"}
# Initial segments of a search
READABLE |= {"Nat.Upto"}
# Output encoding on a stack machine
READABLE |= {"Turing.PartrecToTM2.Γ'", "Turing.PartrecToTM2.K'", "Turing.PartrecToTM2.Cfg'"}
# Coded topological bases
READABLE |= {"Ctop", "Ctop.Realizer", "Ctop.Realizer.σ", "Ctop.Realizer.F", "Ctop.f"}
# Fibres of a map
READABLE |= {"Function.Fiber"}
# Complete types
READABLE |= {"FirstOrder.Language.Theory.CompleteType"}
# Graph isomorphisms
READABLE |= {"SimpleGraph.Iso"}
# Two operations on a set.
READABLE |= {"Ring", "Semiring", "CommSemiring", "DivisionRing", "Field", "DivisionSemiring", "Semifield", "EuclideanDomain", "NonAssocRing", "NonAssocSemiring", "NonAssocCommRing", "NonAssocCommSemiring"}
# Multiplicative structures on a set.
READABLE |= {"Monoid", "CommMonoid", "LeftCancelMonoid", "RightCancelMonoid", "CancelMonoid", "CancelCommMonoid", "MonoidWithZero", "CommMonoidWithZero", "GroupWithZero", "CommGroupWithZero", "CommGroup", "DivisionMonoid", "DivisionCommMonoid"}
# Shuffles and graded multiplication.
READABLE |= {"Equiv.Perm.ModSumCongr", "DirectSum.Decomposition", "DirectSum.GRing", "DirectSum.GCommRing", "DirectSum.GSemiring", "DirectSum.GCommSemiring", "DirectSum.GNonUnitalNonAssocSemiring", "DirectSum.GdistribMulAction", "DirectSum.Gmodule", "DirectSum.GAlgebra"}
# Valuative structures and module relations.
READABLE |= {"RootPairingCat", "Valuation.RankLeOne", "Valuation.RankOne", "ValuativeRel.RankLeOneStruct", "ValuativeRel", "Valued", "WithIdeal", "Module.Presentation.RestrictScalarsData", "Module.Presentation.tautological.R", "exteriorPower.presentation.Rels", "AddOreLocalization.AddOreSet", "OreLocalization.OreSet"}
# Isocrystals and module representatives.
READABLE |= {"WittVector.Isocrystal", "WittVector.IsocrystalHom", "WittVector.IsocrystalEquiv", "WittVector.StandardOneDimIsocrystal", "Module.End.UnifEigenvalues", "Module.AEval'", "LieAlgebra.LieCharacter", "WithIdealFilter", "Module.Finite.repr", "Module.Finite.reprₛ", "Polynomial.SplittingFieldAux", "FGModuleRepr.repr"}
# Coefficient rings and graded algebra.
READABLE |= {"localCohomology.SelfLERadical", "LinearAlgebra.FreeProduct.PowerAlgebra", "PolynomialLaw.lifts", "CommRing.Pic.AsModule", "HomogeneousSubsemiring", "HomogeneousSubmodule", "HomogeneousSubmodule.toSubmodule", "HomogeneousSubsemiring.toSubsemiring", "AlgebraicClosure.Monics", "Algebra.Presentation.Quotient", "Algebra.Presentation.Core", "AddSubgroup.LeftTransversal", "Valuation.Uniformizer", "ValuationRing.ValueGroup"}
# Actions, relative orders and finite elements.
READABLE |= {"MulAction", "AddAction", "DistribMulAction", "VAddCon", "VAddCon.Quotient", "RelUpperSet", "RelLowerSet", "SubStarSemigroup", "ArchimedeanClass.FiniteElement", "ArchimedeanClass.FiniteResidueField", "IterateMulAct", "IterateAddAct", "Module.Grassmannian", "CyclotomicField", "PadicAlgCl"}
# Algebraic maps and underlying sets.
READABLE |= {"ModuleCat.Derivation", "ModuleCat.AlternatingMap", "Bimod.Hom", "Bimod.X", "FinBddDistLat.Hom", "QuadraticModuleCat.Hom", "MonCat.FilteredColimits.M", "AddMonCat.FilteredColimits.M", "TopModuleCat.Hom", "GrpCat.SurjectiveOfEpiAuxs.XWithInfinity", "TypeCat.Hom"}
# Models, quotients and field extensions.
READABLE |= {"Algebra.Presentation.ModelOfHasCoeffs", "IsDedekindDomain.FiniteAdeleRing", "AddLocalization.Away", "IntermediateField.Lifts", "FiniteField.Extension", "AlgebraicClosure.Vars", "FGAlgCatSkeleton", "Subgroup.LeftTransversal", "DoubleCoset.Quotient", "IsIdempotentElem.Corner", "LieAlgebra.Extension.L", "ValuationSubring.ValueGroup"}
# Cones, orders and algebraic structures.
READABLE |= {"LieRinehartAlgebra.Hom", "LieRinehartSubalgebra", "RootPairing.InvariantForm", "Module.Basis.SmithNormalForm", "Polynomial.Sequence", "RingCone", "GroupCone", "AddGroupCone", "MulArchimedeanOrder", "ArchimedeanOrder", "DegLex", "QuaternionGroup"}
# Inductive trees of multivariate polynomial functors
READABLE |= {"MvPFunctor.W", "MvPFunctor.WPath"}
# Indexed partitions and equidecompositions
READABLE |= {"IndexedPartition", "IndexedPartition.Quotient", "Equidecomp"}
# Integer and fractional parts
READABLE |= {"GenContFract.IntFractPair"}
# Tree presentations of natural numbers
READABLE |= {"WType.Natα", "WType.Natβ"}
# Tree presentations of lists
READABLE |= {"WType.Listα", "WType.Listβ"}
# Encoding and decoding words
READABLE |= {"Computability.Encoding"}
# Length-indexed vectors
READABLE |= {"List.Vector"}
# Multivariate positions
READABLE |= {"MvPFunctor.A", "MvPFunctor.B"}
# Node labels and branches
READABLE |= {"PFunctor.A", "PFunctor.B"}
# Sections on a restricted index set
# The guard is a proposition in a dependent function type. Bundle the index and
# its proof as a subtype (RestrictedFamilyData.sectionEquiv, GapRestrictedSectionData).
# For a transition map, the index is the pair (i, j) with i ≤ j.
RESTRICTIONS = {"LE.le", "LT.lt", "Eq", "Ne", "Membership.mem"}
# Functions on set representatives
READABLE |= {"ZFSet.Definable₁", "ZFSet.Definable₂"}
# Encoding range
READABLE |= {"ULower"}
# Curried functions
READABLE |= {"Function.FromTypes"}
# Hereditarily finite lists and sets with atoms
READABLE |= {"Lists", "Lists'", "Finsets"}
# Pell solutions
READABLE |= {"Pell.Solution₁"}
# Logical symbols and field axioms
READABLE |= {"FirstOrder.Language.Constants", "FirstOrder.Language.Symbols", "FirstOrder.Field.FieldAxiom", "FirstOrder.ringFunc", "FirstOrder.presburgerFunc"}
# Finite subgraphs and deletion
READABLE |= {"SimpleGraph.ComponentCompl"}
# Tape transitions
READABLE |= {"Turing.TM1.Stmt", "Turing.TM1.Cfg"}
# Stack transitions
READABLE |= {"Turing.TM2.Stmt", "Turing.TM2.Cfg"}
# Compilation of recursive programs
READABLE |= {"Turing.ToPartrec.Code", "Turing.ToPartrec.Cont", "Turing.PartrecToTM2.Cont'", "Turing.PartrecToTM2.Λ'", "Turing.PartrecToTM2.Stmt'"}
# Discrete tilings
READABLE |= {"DiscreteTiling.Prototile", "DiscreteTiling.Protoset", "DiscreteTiling.PlacedTile"}
# Complex periods
READABLE |= {"PeriodPair"}
# Singleton structures and well-founded relations
READABLE |= {"Unique", "WellFoundedRelation"}
# Cubic coefficients
READABLE |= {"Cubic"}
# Classes and indexed arrays
READABLE |= {"Class", "Holor", "HolorIndex"}
# Truncation and type synonyms
READABLE |= {"Trunc", "SetSemiring", "DomAddAct"}
# Families of types and labelled trees
READABLE |= {"WType", "Hamming"}
# Localizations, sections and operators.
READABLE |= {"PrimeSpectrum.PiLocalization", "MaximalSpectrum.PiLocalization", "PrimeSpectrum.BasicConstructibleSetData", "PrimeSpectrum.ConstructibleSetData", "FGAlgCat", "GroupExtension.Section", "AddGroupExtension.Section", "CommutatorRing", "LieModule.Cohomology.oneCochain", "TrivialLieModule", "VertexOperator", "HVertexOperator"}
# Powers and completions.
READABLE |= {"Homogenization", "FGModuleRepr", "ModN", "ModP", "SymmetricPower", "RayVector", "Algebra.GrothendieckGroup", "Algebra.GrothendieckAddGroup", "Field.absoluteGaloisGroup", "LaurentSeries.RatFuncAdicCompl", "DihedralGroup", "IteratedWreathProduct", "GaloisField"}
# Algebra colimits and presentations.
READABLE |= {"MonCat.Colimits.Prequotient", "MonCat.Colimits.ColimitType", "RingCat.Colimits.Prequotient", "RingCat.Colimits.ColimitType", "CommRingCat.Colimits.Prequotient", "CommRingCat.Colimits.ColimitType", "AddCommGrpCat.Colimits.Quot", "FreeAlgebra.Pre", "PresentedMonoid", "PresentedAddMonoid", "CoxeterMatrix.Group", "CartanMatrix.Realisation", "CauSeq.Completion.Cauchy"}
# Algebra maps and universal factorizations.
READABLE |= {"MoritaEquivalence", "Polynomial.UniversalFactorizationRing", "Polynomial.UniversalCoprimeFactorizationRing", "RootPairing.Hom", "RootPairing.End", "RootPairing.RootPositiveForm", "Module.Baer.ExtensionOf", "CliffordAlgebra.EvenHom", "Magma.AssocQuotient", "AddMagma.FreeAddSemigroup", "Equiv.Perm.Basis"}
# Boolean algebras and ordered systems.
READABLE |= {"Booleanisation", "AsBoolAlg", "AsBoolRing", "Heyting.Regular", "Order.PartialIso", "InverseSystem.piLT", "InverseSystem.PEquivOn", "FiniteMulArchimedeanClass", "HahnEmbedding.ArchimedeanStrata", "HahnEmbedding.Seed", "HahnEmbedding.Partial"}
# Ring involutions, localizations and coalgebras.
READABLE |= {"RingInvo", "PreQuasiregular", "Submonoid.LocalizationMap.AwayMap", "AddSubmonoid.LocalizationMap.AwayMap", "Coalgebra.Repr", "GroupLike", "PreTilt", "Associates.FactorSet", "Field.Emb", "StarSubsemiring", "NonUnitalStarSubsemiring", "RestrictScalars", "SMulCon", "SMulCon.Quotient"}
# Face collections and integer polynomial functions
READABLE |= {"PreAbstractSimplicialComplex", "AbstractSimplicialComplex", "Poly"}
# Ordinal notation and Young tableaux
READABLE |= {"NONote", "SemistandardYoungTableau"}
# Rooted trees and well-orders
READABLE |= {"WellOrder", "WellOrder.α", "WellOrder.r", "RootedTree", "RootedTree.α", "SubRootedTree"}
# Type vectors and values of multivariate polynomial functors.
READABLE |= {"TypeVec", "TypeVec.Arrow", "MvPFunctor", "MvPFunctor.Obj"}
# Order extensions, regular elements and formal complements.
READABLE |= {"Booleanisation", "WithBotTop", "Heyting.Regular", "LinearExtension"}
# Nonempty sequences, truncations and semirings of subsets.
READABLE |= {"Stream'.Seq1", "Trunc", "SetSemiring"}
# Tapes with an extra blank distinct from all letters.
READABLE |= {"Turing.Dir", "Turing.Tape", "Turing.ListBlank"}
# Words representing combinatorial lines and subspaces.
READABLE |= {"Combinatorics.Line", "Combinatorics.Subspace"}
# Rectangular arrays, homogeneous finite products and indexed occurrences.
READABLE |= {"Holor", "List.TProd", "Multiset.ToType", "Part"}
# Partial automorphisms, elementary submodels and definable sets.
READABLE |= {"FirstOrder.Language.PartialEquiv", "FirstOrder.Language.ElementarySubstructure", "FirstOrder.Language.DefinableSet"}
# Subgraphs, independent partitions and equal parts.
READABLE |= {"SimpleGraph.Finsubgraph", "SimpleGraph.Partition", "SimpleGraph.CompleteEquipartiteSubgraph"}
# Lie extensions and rack constructions.
READABLE |= {"LieAlgebra.Extension", "LieAlgebra.SemiDirectSum", "LieAlgebra.ofTwoCocycle", "LieAlgebra.loopAlgebra", "ShelfHom", "Quandle.Conj", "Rack.EnvelGroup", "Rack.PreEnvelGroup", "Group.Presentation", "MulAction.IwasawaStructure"}
# Normal words and matrix groups.
READABLE |= {"HNNExtension", "HNNExtension.NormalWord", "HNNExtension.NormalWord.TransversalPair", "HNNExtension.NormalWord.ReducedWord", "Monoid.PushoutI", "Monoid.PushoutI.NormalWord", "Monoid.PushoutI.NormalWord.Pair", "Monoid.PushoutI.NormalWord.Transversal", "Monoid.CoprodI.Word.Pair", "Matrix.TransvectionStruct", "Matrix.ProjectiveSpecialLinearGroup", "DMatrix", "FixedDetMatrix"}
# Module presentations, congruences and free products.
READABLE |= {"Module.Relations.G", "Module.Relations.R", "Module.Relations.Quotient", "Module.Relations.Solution.IsPresentationCore", "Module.Presentation.CokernelData", "ModuleCon", "ModuleCon.Quotient", "LinearAlgebra.FreeProduct", "LinearAlgebra.FreeProduct.FreeTensorAlgebra"}
# Directed systems and standard etale algebras.
READABLE |= {"DirectLimit", "TypeCat.Fun", "Module.DirectLimit", "Ring.DirectLimit", "AddCommGroup.DirectLimit", "StandardEtalePair", "StandardEtalePair.Ring"}
# Coequalizers in sets.
READABLE |= {"Function.Coequalizer"}
# Structure-preserving maps between Heyting algebras and their duals.
DEVICES["map"] += " HeytingHom CoheytingHom BiheytingHom"
# Closed intervals with their endpoints and ordered copies of pairs.
READABLE |= {"NonemptyInterval", "Lex", "Colex"}
# Equivalences of first-order languages.
READABLE |= {"FirstOrder.Language.LEquiv"}
# Degrees under many-one reductions.
READABLE |= {"ManyOneDegree"}
# Chains and bundled additive units.
READABLE |= {"PartialOrder.NonemptyFiniteChains", "OmegaCompletePartialOrder.Chain", "AddUnits"}
# Compatible topologies and uniform filters.
READABLE |= {"GroupTopology", "AddGroupTopology", "RingTopology", "CauchyFilter"}
# Fibers, pullback points and finitary operations.
READABLE |= {"Function.Pullback", "Function.FromTypes", "Function.OfArity"}
DEVICES["subset"] += " Function.Fiber"
# Actions, representations and orbit sets.
READABLE |= {"ContAction", "Action.V", "Action.Hom", "Representation.asModule", "Rep", "TopRep", "Rep.Hom", "TopRep.Hom", "TopRep.V", "Subrepresentation", "ContRepresentation.Equiv", "ConjClasses", "AddConjClasses", "AddAction.orbitRel.Quotient", "DomMulAct"}
DEVICES["map"] += " Monoid.End"
# Graded localizations and completions.
READABLE |= {"HomogeneousLocalization", "HomogeneousLocalization.AtPrime", "HomogeneousLocalization.Away", "HomogeneousLocalization.NumDenSameDeg", "ValuativeRel.ValueGroupWithZero", "IsDedekindDomain.HeightOneSpectrum.adicCompletion", "AbsoluteValue.IsAdmissible", "AbsoluteValue.Completion", "Valuation.Completion", "AdicCompletion.AdicCauchySequence", "Polynomial.MonicDegreeEq", "StandardEtalePresentation"}
# Group extensions, free products and actions.
READABLE |= {"GroupExtension", "GroupExtension.Equiv", "GroupExtension.Splitting", "AddGroupExtension", "AddGroupExtension.Equiv", "AddGroupExtension.Splitting", "IsFreeGroup.Generators", "IsFreeAddGroup.Generators", "Monoid.CoprodI", "Monoid.CoprodI.Word", "Monoid.CoprodI.NeWord", "MulSemiringActionHom", "MulDistribMulActionHom"}
DEVICES["subset"] += " FiniteIndexNormalAddSubgroup"
# Coordinates, forms and algebra actions.
READABLE |= {"WeierstrassCurve.Jacobian.Point", "WeierstrassCurve.Projective.Point", "CartanMatrix.Generators", "WithConv", "Module.AEval", "QuaternionAlgebra.Basis", "MulAlgebraNorm", "QuadraticModuleCat", "Algebra.H1Cotangent"}
DEVICES["map"] += " LinearMap.BilinForm.Isometry LinearMap.BilinForm.IsometryEquiv"
# Boundary sets of compositions and Dyck steps.
READABLE |= {"CompositionAsSet", "DyckStep"}
# Algebra extensions, generators and homomorphisms.
READABLE |= {"Algebra.Extension.Ring", "Algebra.Extension.H1Cotangent", "Algebra.Extension.CotangentSpace", "Algebra.Generators", "Algebra.Generators.Ring", "Algebra.Generators.Hom", "LieAlgebra.Basis", "AlgebraNorm"}
DEVICES["map"] += " RingAut NonUnitalStarRingHom"
# Binary numerals.
READABLE |= {"PosNum", "Num", "ZNum", "SNum", "NzsNum"}
# Nonempty words and computations.
READABLE |= {"FreeSemigroup", "FreeAddSemigroup", "Computation"}
# Families of elements and maps of complete lattices.
READABLE |= {"Order.Cofinal", "Flag", "CompleteSublattice"}
DEVICES["map"] += " sInfHom"
# Simple and regular continued fractions over a field and an ordered field respectively.
READABLE |= {"ContFract"}
DEVICES["property"] += " SimpContFract"
# The time bounds and machines are witnesses for a property of the function.
READABLE |= {"TuringDegree"}
DEVICES["property"] += " Turing.TM2Computable Turing.TM2ComputableInTime Turing.TM2ComputableInPolyTime"
# Residue fields, fibers and extensions.
READABLE |= {"Ideal.Cotangent", "Ideal.ResidueField", "Ideal.Fiber", "QuotSMulTop", "Localization.Away", "Module.Free.ChooseBasisIndex", "Polynomial.Gal", "Algebra.Extension", "Algebra.Extension.Hom", "Algebra.Extension.Cotangent"}
# Every map uses the source language, transported across an explicit equality with the target language.
DEVICES["map"] += " FirstOrder.Language.Hom FirstOrder.Language.Embedding FirstOrder.Language.ElementaryEmbedding FirstOrder.Language.Equiv"
# Arrows with both endpoints, wide subquivers and one-vertex quivers.
READABLE |= {"Quiver.Symmetrify", "WideSubquiver", "Quiver.SingleObj"}
# Ordinal positions and models keep the ordinal or theory with the object.
READABLE |= {"Ordinal.ToType", "FirstOrder.Language.Theory.ModelType", "PEmpty"}
# Objects and morphisms of large categories.
READABLE |= {'Born', 'Compactum', 'FinTopCat', 'GrpWithZero', 'TwoP', 'TopCommRingCat'}
# Changes of notation, the dual order and self maps.
READABLE |= {"OrderDual", "Additive", "Multiplicative", "MulOpposite", "ConjAct", "Function.End"}
# Internal bimodules, systems of relations, residue fields and root pairings.
READABLE |= {"Bimod", "IsLocalRing.ResidueField", "Module.Relations", "Module.Relations.Solution", "Module.Presentation", "RootPairing", "RootPairing.Equiv", "RootPairing.Aut"}
# Finite-dimensional special linear groups, free generating families, and open normal subgroups.
READABLE |= {"OpenNormalSubgroup", "OpenNormalAddSubgroup", "FreeGroupBasis", "FreeAddGroupBasis", "SpecialLinearGroup", "RegularWreathProduct", "CharacterModule", "WithAbs"}
DEVICES["map"] += " AddConstMap AddConstEquiv"
# Canonical field extensions, formal surds and the additive localization.
READABLE |= {"Polynomial.SplittingField", "AlgebraicClosure", "Perfection", "FDRep", "Zsqrtd", "AddLocalization"}
DEVICES["subset"] += " FiniteIndexNormalSubgroup LocalSubring"
# Polynomial functors, their tree types and binary search trees.
READABLE |= {"PFunctor", "PFunctor.W", "PFunctor.M", "WType", "Ordnode", "Ordset"}
# Infinite streams, sequences that can terminate, and sequences that allow delays.
READABLE |= {"Stream'", "Stream'.Seq", "Stream'.WSeq"}
# Ordered pairs, free additive magmas and matroids specified by independence.
READABLE |= {"TwoPointing", "FreeAddMagma", "GenContFract.Pair", "IndepMatroid"}
# Finite machines, formats and integration flags are carried with their data.
READABLE |= {"Turing.FinTM2", "FP.Float", "FP.RMode", "BoxIntegral.IntegrationParams", "Complex.UnitDisc", "Complex.UnitClosedDisc"}
# Graded algebras carry natural-number gradings. The degree, action and prime are retained.
READABLE |= {"GradedAlgHom", "GradedTensorProduct", "PolynomialLaw", "MaximalSpectrum", "TruncatedWittVector", "SemidirectProduct", "TensorPower"}
# Index sets travel with tensors, presentations and summable families.
READABLE |= {"PiTensorProduct", "Algebra.Presentation", "Algebra.PreSubmersivePresentation", "Algebra.SubmersivePresentation", "HahnSeries.SummableFamily"}
# Subactions are invariant subsets. A valuation is carried with its valued copy and value group.
DEVICES["subset"] += " SubMulAction SubAddAction"
READABLE |= {"QuadraticAlgebra", "FractionRing", "AddOreLocalization", "WithVal", "MonoidWithZeroHom.ValueGroup₀"}
# Finite positions and partitions carry the length. The two segment embeddings use strict orders.
READABLE |= {"EInt", "Fin2", "OrderedFinpartition", "PUnit", "InitialSeg", "PrincipalSeg"}
# Quaternion algebras and elements of completions and localizations carry their parameters.
READABLE |= {"QuaternionAlgebra", "AdicCompletion", "LocalizedModule", "Localization.AtPrime", "OreLocalization"}
# Quotient elements carry their congruence or generating relation. A power basis carries its generator.
READABLE |= {"RingCon.Quotient", "Con.Quotient", "AddCon.Quotient", "Quot", "RingQuot", "PowerBasis"}
# A first-order symbol carries its language and arity. A formula carries its language and context size.
READABLE |= {"FirstOrder.Language.LHom", "FirstOrder.Language.Functions",
             "FirstOrder.Language.Relations", "FirstOrder.Language.BoundedFormula"}
# Index categories of finite diagrams. The two labels are objects of the discrete category.
READABLE |= {"CategoryTheory.Limits.WalkingParallelPair", "CategoryTheory.Limits.WalkingSpan",
             "CategoryTheory.Limits.WalkingCospan", "CategoryTheory.Limits.WalkingReflexivePair",
             "CategoryTheory.WalkingIso"}
DEVICES["object of the discrete category"] = "CategoryTheory.Limits.WalkingPair"
DEVICES["arrow"] += " CategoryTheory.Limits.WalkingParallelPairHom CategoryTheory.Limits.WalkingCospan.Hom CategoryTheory.Limits.WalkingReflexivePair.Hom"
# Tuples carry the length equality of List.Vector and Sym.
DEVICES["list"] += " List.Vector"
DEVICES["multiset"] = (DEVICES.get("multiset", "") + " Sym").strip()
# JE, checkpoint 3: chain complexes, short complexes, split simplicial objects, connected components of simplicial sets, cylinder and
# path objects, homotopy classes, the homotopy categories of a model category, the augmented simplex category and the category
# presented by the simplicial identities as sorts
READABLE |= {"ChainComplex", "CategoryTheory.ShortComplex", "CategoryTheory.SimplicialObject.Split",
             "CategoryTheory.SimplicialObject.Splitting", "SSet.π₀", "HomotopicalAlgebra.Cylinder", "HomotopicalAlgebra.PathObject",
             "HomotopicalAlgebra.LeftHomotopyClass", "HomotopicalAlgebra.RightHomotopyClass",
             "HomotopicalAlgebra.CofibrantObject.HoCat", "HomotopicalAlgebra.FibrantObject.HoCat",
             "HomotopicalAlgebra.BifibrantObject.HoCat", "AugmentedSimplexCategory", "SimplexCategoryGenRel"}
for _d, _hs in {
    # (a homotopy, a homotopy equivalence, an extra degeneracy: the statement that there is one, `$f$ is homotopic to $g$`)
    "homotopic": """HomotopyEquiv CategoryTheory.ShortComplex.Homotopy CategoryTheory.ShortComplex.HomotopyEquiv
        CategoryTheory.SimplicialObject.Homotopy CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy
        HomotopicalAlgebra.Cylinder.LeftHomotopy HomotopicalAlgebra.Precylinder.LeftHomotopy
        HomotopicalAlgebra.PathObject.RightHomotopy HomotopicalAlgebra.PrepathObject.RightHomotopy""",
    "arrow": "CategoryTheory.ShortComplex.Hom",
    # (a factorization, a map on homology: its morphisms; a cylinder without its weak equivalence: its inclusions)
    "legs": """CategoryTheory.MorphismProperty.MapFactorizationData CategoryTheory.ShortComplex.HomologyMapData
        HomotopicalAlgebra.Precylinder HomotopicalAlgebra.PrepathObject""",
}.items():
    DEVICES[_d] = (DEVICES.get(_d, "") + " " + _hs).strip()
# JE: end (checkpoint 3)
# JE, checkpoint 4: simplicial subsets with their skeleta, edges, extension classes, cochains of the Hom complex, double complexes,
# the homotopy category of cochain complexes, and functors between categories with classes of morphisms
READABLE |= {"SSet.Subcomplex", "SSet.S", "SSet.N", "SSet.Edge", "CategoryTheory.Abelian.Ext", "CochainComplex.HomComplex.Cochain",
             "CochainComplex.HomComplex.Cocycle", "HomologicalComplex₂", "HomotopyCategory"}
# (a functor that carries one class of morphisms into the other: `$F$ is compatible with $W$ and $V$`)
DEVICES["arrow"] = (DEVICES.get("arrow", "") + " CategoryTheory.LocalizerMorphism").strip()
# JE: end (checkpoint 4)
# A sheaf is a presheaf F with the condition that F is a sheaf for J.
# Morphisms are natural transformations between two such presheaves.
DEVICES["sheaf"] = "CategoryTheory.Sheaf"
# A presheaf of modules carries its presheaf of rings, tested in GapSiteModules.
READABLE |= {"PresheafOfModules"}
# A sheaf of modules is a presheaf of modules satisfying both sheaf conditions.
DEVICES["sheaf of modules"] = "SheafOfModules"
# Resolutions with their objects, truncated simplicial sets with their levels.
READABLE |= {"CategoryTheory.ProjectiveResolution", "CategoryTheory.InjectiveResolution", "SSet.Truncated"}
# Objects with their functors or defining classes, and formal coproducts with their indexing types.
READABLE |= {"CategoryTheory.Grothendieck", "CategoryTheory.ObjectProperty.FullSubcategory", "CategoryTheory.Limits.FormalCoproduct"}
# Endomorphisms, automorphisms, mono factorizations and weak limit cones carry their indices.
READABLE |= {"CategoryTheory.End", "CategoryTheory.Aut", "CategoryTheory.Limits.MonoFactorisation",
             "CategoryTheory.Limits.WeakLimitCone"}
# A weak limit cone includes the chosen lifts, and a square is a natural transformation between two composites.
DEVICES["weak limit cone"] = "CategoryTheory.Limits.IsWeakLimit"
DEVICES["square of functors"] = "CategoryTheory.TwoSquare"
# An extension carries both functors and the comparison transformation.
READABLE |= {"CategoryTheory.Functor.LeftExtension", "CategoryTheory.Functor.RightExtension"}
# Morphisms in the ambient category with both endpoints and both components checked.
DEVICES["restricted comma category"] = "CategoryTheory.MorphismProperty.Over CategoryTheory.MorphismProperty.Under CategoryTheory.MorphismProperty.Comma"
# Bundled maps with homology choices at both ends, and a resolution over its functor.
READABLE |= {"CategoryTheory.ShortComplex.LeftHomologyMapData", "CategoryTheory.ShortComplex.RightHomologyMapData",
             "CategoryTheory.Abelian.LeftResolution"}
# Existence of a diagonal for the appropriate difference of parallel maps in the arrow category.
DEVICES["arrow homotopy"] = "CategoryTheory.Arrow.LeftHomotopy CategoryTheory.Arrow.RightHomotopy"
# A small diagram includes its shape, and each multifork or multicofork carries its diagram.
READABLE |= {"CategoryTheory.Limits.MulticospanShape", "CategoryTheory.Limits.MultispanShape",
             "CategoryTheory.Limits.MulticospanIndex", "CategoryTheory.Limits.MultispanIndex",
             "CategoryTheory.Limits.Multifork", "CategoryTheory.Limits.Multicofork"}
# Both walking categories occur as objects of the category of small categories.
DEVICES["walking multicospan or multispan"] = "CategoryTheory.Limits.WalkingMulticospan CategoryTheory.Limits.WalkingMultispan"
# Existence of (co)limit data for the comparison transformation, globally or at the indicated object.
DEVICES["pointwise universal"] = "CategoryTheory.Functor.LeftExtension.IsPointwiseLeftKanExtension CategoryTheory.Functor.LeftExtension.IsPointwiseLeftKanExtensionAt CategoryTheory.Functor.RightExtension.IsPointwiseRightKanExtension CategoryTheory.Functor.RightExtension.IsPointwiseRightKanExtensionAt"
# The matrix category has finite families as objects and matrices as morphisms.
READABLE |= {"CategoryTheory.Mat_"}
# The four constructions return objects in the category of small categories.
DEVICES["category associated to a monoid"] = "CategoryTheory.SingleObj"
DEVICES["pairwise category"] = "CategoryTheory.Pairwise CategoryTheory.Pairwise.Hom"
DEVICES["induced category"] = "CategoryTheory.InducedCategory"
DEVICES["quotient category"] = "CategoryTheory.Quotient CategoryTheory.Quotient.Hom"
# A functor on each hom category, with the indicated comparisons.
READABLE |= {"CategoryTheory.Pseudofunctor", "CategoryTheory.LaxFunctor",
             "CategoryTheory.OplaxFunctor", "CategoryTheory.PrelaxFunctor"}
# Locally discrete lifts have precisely the ordinary categories as source and target of their object maps.
DEVICES["locally discrete lift"] = "CategoryTheory.LocallyDiscrete"
# Condensed and light condensed objects on the respective coherent sites.
READABLE |= {"Condensed", "LightCondensed", "CondensedSet", "CondensedAb", "CondensedMod"}
# Extensions and lifts retain both one-cells and the comparison two-cell.
READABLE |= {"CategoryTheory.Bicategory.LeftExtension", "CategoryTheory.Bicategory.RightExtension",
             "CategoryTheory.Bicategory.LeftLift", "CategoryTheory.Bicategory.RightLift",
             "CategoryTheory.Bicategory.Adjunction", "CategoryTheory.Bicategory.Adj.Hom"}
DEVICES["bicategorical adjunction"] = "CategoryTheory.Bicategory.Adj"
DEVICES["universal bicategorical extension or lift"] = "CategoryTheory.Bicategory.LeftExtension.IsKan CategoryTheory.Bicategory.RightExtension.IsKan CategoryTheory.Bicategory.LeftLift.IsKan CategoryTheory.Bicategory.RightLift.IsKan"
DEVICES["absolute bicategorical extension or lift"] = "CategoryTheory.Bicategory.LeftExtension.IsAbsKan CategoryTheory.Bicategory.LeftLift.IsAbsKan CategoryTheory.Bicategory.RightLift.IsAbsKan"
# Structured functors with their chosen comparison maps and forgetful operations.
READABLE |= {"CategoryTheory.LeftExactFunctor", "CategoryTheory.RightExactFunctor",
             "CategoryTheory.ExactFunctor", "CategoryTheory.AdditiveFunctor",
             "CategoryTheory.LaxMonoidalFunctor", "CategoryTheory.LaxBraidedFunctor",
             "CategoryTheory.StrictlyUnitaryLaxFunctor", "CategoryTheory.StrictlyUnitaryPseudofunctor",
             "CategoryTheory.SubmonoidFunctor"}
# Elements of limits and colimits of set-valued diagrams, bundled factorizations and diagonal fillers.
READABLE |= {"CategoryTheory.Limits.limit", "CategoryTheory.Limits.colimit",
             "CategoryTheory.Limits.ImageFactorisation", "CategoryTheory.Limits.StrongEpiMonoFactorisation",
             "CategoryTheory.CommSq.LiftStruct"}
DEVICES["universal mono factorization"] = "CategoryTheory.Limits.IsImage"
DEVICES["limit or colimit of shape"] = "CategoryTheory.ObjectProperty.LimitOfShape CategoryTheory.ObjectProperty.ColimitOfShape"
# Shifted morphisms, differential objects and coherent families indexed by the integers.
READABLE |= {"CategoryTheory.SingleFunctors", "CategoryTheory.SingleFunctors.Hom",
             "CategoryTheory.ShiftedHom", "CategoryTheory.DifferentialObject",
             "CategoryTheory.DifferentialObject.Hom", "CategoryTheory.Functor.ShiftSequence"}
DEVICES["graded differential object"] = "CategoryTheory.GradedObjectWithShift"
# Enrichment over a monoidal base and constructions for parametrized functors.
READABLE |= {"CategoryTheory.EnrichedCat", "CategoryTheory.EnrichedFunctor",
             "CategoryTheory.EnrichedNatTrans", "CategoryTheory.ForgetEnrichment",
             "CategoryTheory.Functor.PushoutObjObj", "CategoryTheory.Functor.PullbackObjObj",
             "CategoryTheory.ParametrizedAdjunction", "CategoryTheory.Functor.HomObj"}
# Categorical presentations and universal properties.
READABLE |= {"CategoryTheory.Limits.LimitPresentation", "CategoryTheory.Limits.ColimitPresentation",
             "CategoryTheory.EffectiveEpiFamilyStruct", "CategoryTheory.Ind",
             "CategoryTheory.Limits.IndObjectPresentation", "CategoryTheory.Limits.IndObjectPresentation.I",
             "CategoryTheory.IndParallelPairPresentation"}
DEVICES["universal structured or costructured arrow"] = "CategoryTheory.StructuredArrow.IsUniversal CategoryTheory.CostructuredArrow.IsUniversal"
DEVICES["dense at an object"] = "CategoryTheory.Functor.DenseAt"
# Categorical localization and common denominators.
READABLE |= {"CategoryTheory.MorphismProperty.LeftFraction", "CategoryTheory.MorphismProperty.RightFraction",
             "CategoryTheory.MorphismProperty.LeftFraction₂", "CategoryTheory.MorphismProperty.LeftFraction₃",
             "CategoryTheory.MorphismProperty.RightFraction₂", "CategoryTheory.MorphismProperty.Localization",
             "CategoryTheory.Localization.SmallHom", "CategoryTheory.Localization.Construction.LocQuiver",
             "CategoryTheory.MorphismProperty.LeftFraction.Localization",
             "CategoryTheory.MorphismProperty.LeftFraction.Localization.Hom"}
DEVICES["strict universality with a fixed target"] = "CategoryTheory.Localization.StrictUniversalPropertyFixedTarget"
DEVICES["functor inverting a class of morphisms"] = "CategoryTheory.MorphismProperty.FunctorsInverting"
# Cell attachments, factorizations and restricted arrows.
READABLE |= {"HomotopicalAlgebra.AttachCells", "HomotopicalAlgebra.AttachCells.ι",
             "HomotopicalAlgebra.RelativeCellComplex", "HomotopicalAlgebra.RelativeCellComplex.Cells",
             "CategoryTheory.MorphismProperty.FactorizationData", "CategoryTheory.MorphismProperty.FunctorialFactorizationData",
             "CategoryTheory.MorphismProperty.Arrow", "CategoryTheory.MorphismProperty.CostructuredArrow",
             "CategoryTheory.MorphismProperty.Comma.Hom"}
DEVICES["transfinite composition in a class of morphisms"] = "CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape"
# Presieve diagrams, gluing and one-hypercovers.
READABLE |= {"CategoryTheory.Presieve.category", "CategoryTheory.GrothendieckTopology.MayerVietorisSquare",
             "CategoryTheory.GlueData.J", "CategoryTheory.GlueData'", "CategoryTheory.GlueData'.J",
             "CategoryTheory.PreOneHypercover.I₁'", "CategoryTheory.PreOneHypercover.Homotopy",
             "CategoryTheory.Functor.PreOneHypercoverDenseData", "CategoryTheory.Functor.OneHypercoverDenseData"}
DEVICES["level one index with both level zero indices"] = "CategoryTheory.PreOneHypercover.I₁"
# Strict pseudofunctor data, profunctors and bicategorical diagrams.
READABLE |= {"CategoryTheory.StrictPseudofunctor", "CategoryTheory.StrictPseudofunctorCore",
             "CategoryTheory.StrictPseudofunctorPreCore", "CategoryTheory.Profunctor",
             "CategoryTheory.ProfunctorCore", "CategoryTheory.ProfunctorCore.Hom",
             "CategoryTheory.Limits.CatCospanTransform", "CategoryTheory.Span", "CategoryTheory.Span.SpanBicat",
             "CategoryTheory.FreeBicategory", "CategoryTheory.FreeBicategory.Hom", "CategoryTheory.FreeBicategory.Hom₂"}
# Category-valued pseudofunctors, descent and Yoneda sections.
READABLE |= {"CategoryTheory.Pseudofunctor.Grothendieck", "CategoryTheory.Pseudofunctor.CoGrothendieck",
             "CategoryTheory.Pseudofunctor.DescentData", "CategoryTheory.Pseudofunctor.DescentData'",
             "CategoryTheory.Pseudofunctor.DescentDataAsCoalgebra", "CategoryTheory.Pseudofunctor.ObjectProperty",
             "CategoryTheory.Pseudofunctor.ObjectProperty.Obj", "CategoryTheory.OverPresheafAux.YonedaCollection",
             "CategoryTheory.OverPresheafAux.OverArrows", "CategoryTheory.SubobjectRepresentableBy"}
# Natural transformations and modifications between functors of bicategories.
READABLE |= {"CategoryTheory.Lax.LaxTrans", "CategoryTheory.Lax.OplaxTrans", "CategoryTheory.Lax.StrongTrans",
             "CategoryTheory.Oplax.LaxTrans", "CategoryTheory.Oplax.OplaxTrans", "CategoryTheory.Oplax.StrongTrans",
             "CategoryTheory.Pseudofunctor.StrongTrans", "CategoryTheory.Lax.LaxTrans.StrongCore",
             "CategoryTheory.Oplax.OplaxTrans.StrongCore",
             "CategoryTheory.Lax.LaxTrans.Modification", "CategoryTheory.Lax.LaxTrans.Hom",
             "CategoryTheory.Lax.OplaxTrans.Modification", "CategoryTheory.Lax.OplaxTrans.Hom",
             "CategoryTheory.Oplax.LaxTrans.Modification", "CategoryTheory.Oplax.LaxTrans.Hom",
             "CategoryTheory.Oplax.OplaxTrans.Modification", "CategoryTheory.Oplax.OplaxTrans.Hom",
             "CategoryTheory.Oplax.StrongTrans.Modification", "CategoryTheory.Oplax.StrongTrans.Hom",
             "CategoryTheory.Pseudofunctor.StrongTrans.Modification", "CategoryTheory.Pseudofunctor.StrongTrans.Hom"}
# Cones over special diagrams and their indexing categories.
READABLE |= {"CategoryTheory.IsSplitEqualizer", "CategoryTheory.IsSplitCoequalizer", "CategoryTheory.Limits.ReflexiveCofork",
             "CategoryTheory.Limits.Trident", "CategoryTheory.Limits.Cotrident", "CategoryTheory.Limits.WalkingParallelFamily",
             "CategoryTheory.Limits.WidePullbackCone", "CategoryTheory.Limits.WidePullbackShape", "CategoryTheory.Limits.Wedge",
             "CategoryTheory.Limits.Cowedge", "CategoryTheory.Limits.WeightedCone", "CategoryTheory.Limits.WeightedCone.IsLimit"}
# Set-valued diagrams, their sections and presentations.
READABLE |= {"CategoryTheory.Functor.CoconeTypes", "CategoryTheory.Functor.CoconeTypes.IsColimitCore",
             "CategoryTheory.Functor.ColimitType", "CategoryTheory.Limits.CofanTypes",
             "CategoryTheory.Limits.DiagramOfCones", "CategoryTheory.Limits.DiagramOfCocones",
             "CategoryTheory.Bicone", "CategoryTheory.BiconeHom", "CategoryTheory.Limits.ImageMap",
             "CategoryTheory.NonemptyParallelPairPresentationAux.K", "CategoryTheory.Limits.Types.PullbackObj",
             "CategoryTheory.Limits.Types.Pushout", "CategoryTheory.Limits.Types.Pushout'",
             "CategoryTheory.Limits.MulticospanIndex.sections"}
DEVICES["element of the vertex set of a cone of sets"] = "CategoryTheory.Limits.Cone.pt"
DEVICES["element of the vertex set of a cocone of sets"] = "CategoryTheory.Functor.CoconeTypes.pt"
# Presentations, localizer resolutions and transfinite constructions.
READABLE |= {"CategoryTheory.ProjectivePresentation", "CategoryTheory.InjectivePresentation",
             "CategoryTheory.Functor.EffectivePresentation", "CategoryTheory.Factorisation", "CategoryTheory.Factorisation.Hom",
             "CategoryTheory.FilteredObject", "CategoryTheory.FilteredObject.Hom", "CategoryTheory.TransfiniteCompositionOfShape",
             "CategoryTheory.SmallObject.SuccStruct.Iteration", "CategoryTheory.SmallObject.FunctorObjIndex",
             "CategoryTheory.PreGaloisCategory.PointedGaloisObject", "CategoryTheory.PreGaloisCategory.PointedGaloisObject.Hom",
             "CategoryTheory.LocalizerMorphism.LeftResolution", "CategoryTheory.LocalizerMorphism.RightResolution",
             "CategoryTheory.LocalizerMorphism.LeftResolution.Hom", "CategoryTheory.LocalizerMorphism.RightResolution.Hom"}
# Models, concrete objects, based categories and category encodings.
READABLE |= {"CategoryTheory.ULiftHom", "CategoryTheory.ShrinkHoms", "CategoryTheory.SmallModel",
             "CategoryTheory.BasedCategory", "CategoryTheory.BasedFunctor", "CategoryTheory.BasedNatTrans",
             "CategoryTheory.Cokleisli", "CategoryTheory.Cokleisli.Hom", "CategoryTheory.ToType",
             "CategoryTheory.Dial", "CategoryTheory.Dial.Hom", "CategoryTheory.ActionCategory",
             "CategoryTheory.Bundled", "CategoryTheory.SmallCategoryOfSet", "CategoryTheory.CoreSmallCategoryOfSet",
             "CategoryTheory.CardinalDirectedPoset"}
DEVICES["total object of a based category"] = "CategoryTheory.BasedCategory.obj"
# Tensor comparisons, modules, free constructions and convolution.
READABLE |= {"CategoryTheory.LocalizedMonoidal", "CategoryTheory.Monoidal.Transported",
             "CategoryTheory.Functor.CoreMonoidal", "CategoryTheory.Monoidal.InducingFunctorData",
             "CategoryTheory.MonoidalCategory.DayFunctor", "CategoryTheory.MonoidalCategory.DayConvolution",
             "CategoryTheory.MonoidalCategory.DayConvolutionInternalHom", "CategoryTheory.Mon.Hom",
             "CategoryTheory.Mod", "CategoryTheory.Mod.Hom", "CategoryTheory.MonoidalSingleObj",
             "CategoryTheory.EndMonoidal", "CategoryTheory.Free", "CategoryTheory.FreeMonoidalCategory.Hom",
             "CategoryTheory.FreeMonoidalCategory.NormalMonoidalObject"}
# Summand indices, carrier points and morphisms of categorical algebraic structures.
READABLE |= {"CategoryTheory.Limits.FormalCoproduct.Hom",
             "CategoryTheory.Monad.Algebra.Hom", "CategoryTheory.Comonad.Coalgebra.Hom",
             "CategoryTheory.Endofunctor.Algebra.Hom", "CategoryTheory.Endofunctor.Coalgebra.Hom",
             "CategoryTheory.Kleisli", "CategoryTheory.Kleisli.Hom", "CategoryTheory.AddMod",
             "CategoryTheory.AddMod.Hom", "CategoryTheory.AddMon.Hom", "CategoryTheory.Comon.Hom"}
DEVICES["summand index of a formal coproduct"] = "CategoryTheory.Limits.FormalCoproduct.I"
DEVICES["point of the underlying finite type"] = "CategoryTheory.ObjectProperty.FullSubcategory.obj"
DEVICES["carrier point of an ultrafilter algebra"] = "CategoryTheory.Monad.Algebra.A"
# Bounded diagrams, factorization categories, adjunctions and categorical models.
READABLE |= {"CategoryTheory.IsCardinalFiltered.exists_cardinal_directed.Diagram",
             "CategoryTheory.IsCardinalFiltered.exists_cardinal_directed.DiagramWithUniqueTerminal",
             "CategoryTheory.TwoSquare.StructuredArrowRightwards", "CategoryTheory.TwoSquare.CostructuredArrowDownwards",
             "CategoryTheory.Adjunction.Quadruple", "CategoryTheory.Adjunction.CoreHomEquiv",
             "CategoryTheory.DinatTrans", "CategoryTheory.AsSmall", "CategoryTheory.WideSubcategory",
             "CategoryTheory.InducedWideCategory.Hom", "CategoryTheory.FinCategory.AsType",
             "CategoryTheory.FinCategory.ObjAsType", "CategoryTheory.PreGaloisCategory.AutGalois",
             "CategoryTheory.Functor.WellOrderInductionData"}
# Bicategory constructions and enriched categories.
READABLE |= {"CategoryTheory.Bicategory.LeftAdjoint", "CategoryTheory.Bicategory.RightAdjoint",
             "CategoryTheory.Bicategory.Equivalence", "CategoryTheory.Bicategory.RetractArrow₁",
             "CategoryTheory.Bicategory.Pith", "CategoryTheory.Bicategory.OplaxTrans.ComonadBicat",
             "CategoryTheory.Bicategory.InducedBicategory", "CategoryTheory.Bicategory.InducedBicategory.Hom",
             "CategoryTheory.Bicategory.InducedBicategory.Hom₂", "CategoryTheory.PrelaxFunctorStruct",
             "CategoryTheory.LaxFunctor.PseudoCore", "CategoryTheory.OplaxFunctor.PseudoCore",
             "CategoryTheory.StrictlyUnitaryLaxFunctorCore", "CategoryTheory.StrictlyUnitaryPseudofunctorCore",
             "CategoryTheory.CatEnrichedOrdinary", "CategoryTheory.CatEnriched", "CategoryTheory.TransportEnrichment"}
# Shifted categories, spectral sequences, resolutions and octahedra.
READABLE |= {"CategoryTheory.PullbackShift", "CategoryTheory.OppositeShift", "CategoryTheory.CommShift₂Setup",
             "CategoryTheory.GradedObject.CofanMapObjFun", "CategoryTheory.Meq",
             "CategoryTheory.Abelian.Pseudoelement", "CategoryTheory.ShortComplex.SnakeInput.Hom",
             "CategoryTheory.SpectralSequence", "CategoryTheory.ProjectiveResolution.Hom",
             "CategoryTheory.InjectiveResolution.Hom", "CategoryTheory.Pretriangulated.TriangleMorphism",
             "CategoryTheory.Triangulated.Octahedron", "CategoryTheory.Triangulated.Octahedron'"}
# Lifts, squares, relations and shape indices.
READABLE |= {"CategoryTheory.LiftableCone", "CategoryTheory.LiftableCocone",
             "CategoryTheory.LiftsToLimit", "CategoryTheory.LiftsToColimit",
             "CategoryTheory.Square.Hom", "CategoryTheory.CatCommSq", "CategoryTheory.CommaMorphism",
             "CategoryTheory.Adjunction.CoreHomEquivUnitCounit", "CategoryTheory.Adjunction.CoreUnitCounit",
             "CategoryTheory.Grothendieck.Hom", "CategoryTheory.ConnectedComponents.Component",
             "CategoryTheory.EquivalenceRelation", "CategoryTheory.EffectiveEquivalenceRelation",
             "CategoryTheory.Limits.MultispanIndex.SymmStruct",
             "CategoryTheory.ConcreteCategory.FunctorialSurjectiveInjectiveFactorizationData",
             "CategoryTheory.Sigma.SigmaHom", "CategoryTheory.Functor.WellOrderInductionData.Extension"}
DEVICES["left multicospan index"] = "CategoryTheory.Limits.MulticospanShape.L"
DEVICES["right multicospan index"] = "CategoryTheory.Limits.MulticospanShape.R"
DEVICES["left multispan index"] = "CategoryTheory.Limits.MultispanShape.L"
DEVICES["right multispan index"] = "CategoryTheory.Limits.MultispanShape.R"
# Relations, extensions and indexing categories.
READABLE |= {"CategoryTheory.ReflexiveRelation", "CategoryTheory.SymmetricRelation",
             "CategoryTheory.TransitiveRelation", "CategoryTheory.WithInitial.Hom",
             "CategoryTheory.WithTerminal.Hom", "CategoryTheory.Join.Hom",
             "CategoryTheory.Limits.ColimitPresentation.Total", "CategoryTheory.Limits.ColimitPresentation.Total.Hom",
             "CategoryTheory.OrthogonalReflection.D₁", "CategoryTheory.ShiftMkCore",
             "CategoryTheory.IsCardinalFiltered.exists_cardinal_directed.Diagram.IsTerminal",
             "CategoryTheory.IsFiltered.SmallFilteredIntermediate", "CategoryTheory.IsCofiltered.SmallCofilteredIntermediate",
             "CategoryTheory.Mat_.Hom", "CategoryTheory.Mat", "CategoryTheory.Discrete.Hom",
             "CategoryTheory.CardinalDirectedPoset.SetCardinalLT", "CategoryTheory.GradedObject.TriangleIndexData",
             "CategoryTheory.KleisliCat"}
# Elements, comparisons, refinements and cocycles on sites.
READABLE |= {"CategoryTheory.Presieve.BindStruct", "CategoryTheory.Presieve.FunctorPushforwardStructure",
             "CategoryTheory.GrothendieckTopology.Cover.Relation",
             "CategoryTheory.Functor.OneHypercoverDenseData.SieveStruct",
             "CategoryTheory.Presheaf.FamilyOfElementsOnObjects", "CategoryTheory.Equalizer.FirstObj",
             "CategoryTheory.Equalizer.Sieve.SecondObj", "CategoryTheory.Equalizer.Presieve.SecondObj",
             "CategoryTheory.Equalizer.Presieve.Arrows.FirstObj",
             "CategoryTheory.Equalizer.Presieve.Arrows.SecondObj",
             "CategoryTheory.PresheafOfGroups.ZeroCochain", "CategoryTheory.PresheafOfGroups.OneCochain",
             "CategoryTheory.PresheafOfGroups.OneCocycle", "CategoryTheory.PresheafOfGroups.H1",
             "CategoryTheory.GrothendieckTopology.OneHypercover.Hom",
             "CategoryTheory.GrothendieckTopology.HOneHypercover",
             "CategoryTheory.GrothendieckTopology.OneHypercoverFamily"}
# Points of categorical limits and colimits of sets.
READABLE |= {"CategoryTheory.Limits.Types.Image", "CategoryTheory.Limits.Types.end_",
             "CategoryTheory.Limits.Types.coend"}
DEVICES["binary product point"] = "CategoryTheory.Limits.prod"
DEVICES["binary coproduct point"] = "CategoryTheory.Limits.coprod"
DEVICES["indexed product point"] = "CategoryTheory.Limits.piObj"
DEVICES["indexed coproduct point"] = "CategoryTheory.Limits.sigmaObj"
DEVICES["set equalizer point"] = "CategoryTheory.Limits.equalizer"
DEVICES["set coequalizer point"] = "CategoryTheory.Limits.coequalizer"
DEVICES["set pullback point"] = "CategoryTheory.Limits.pullback"
DEVICES["image factorization point"] = "CategoryTheory.Limits.MonoFactorisation.I"
# Small models, localization targets and concrete arrows.
READABLE |= {"CategoryTheory.Limits.WidePushoutShape", "CategoryTheory.FinalModel",
             "CategoryTheory.InitialModel", "CategoryTheory.FinallySmall.FilteredFinalModel",
             "CategoryTheory.InitiallySmall.CofilteredInitialModel", "CategoryTheory.CountableCategory.ObjAsType",
             "CategoryTheory.CountableCategory.HomAsType", "CategoryTheory.MorphismProperty.Localization'",
             "CategoryTheory.ToHom"}
# The existing induced wide arrow in GapWideArrows carries both objects of the induced category.
READABLE.add("CategoryTheory.InducedWideCategory")
DEVICES["chosen localization object"] = "CategoryTheory.MorphismProperty.HasLocalization.D"
# Cohomology, exact sequences and choices of presentations.
READABLE |= {"CategoryTheory.Sheaf.H", "CategoryTheory.ShortExactSequence",
             "CategoryTheory.TwistShiftData", "CategoryTheory.TwistShiftData.Category",
             "CategoryTheory.Abelian.FreydMitchell.EmbeddingRing",
             "CategoryTheory.Abelian.IsGrothendieckAbelian.OppositeModuleEmbedding.EmbeddingRing"}
DEVICES["subpresheaf generator index"] = "CategoryTheory.Subfunctor.IsFinite.Index"
DEVICES["restricted cover index"] = "CategoryTheory.Precoverage.ZeroHypercover.Small.Index"
DEVICES["dense presentation index"] = "CategoryTheory.Functor.PreOneHypercoverDenseData.I₀"
# Chosen lifting data with explicit projection maps.
READABLE |= {"CategoryTheory.Limits.ChosenPullback", "CategoryTheory.Limits.ChosenPullback.LiftStruct",
             "CategoryTheory.Arrow.LiftStruct", "CategoryTheory.ShortComplex.HomologyMapData"}
# Arrows of the core and natural transformations respecting monad structure.
READABLE |= {"CategoryTheory.CoreHom", "CategoryTheory.MonadHom", "CategoryTheory.ComonadHom"}
# Maps in categorical pullbacks and between cospan diagrams.
READABLE |= {"CategoryTheory.Limits.CategoricalPullback.Hom",
             "CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.Hom",
             "CategoryTheory.Limits.CatCospanTransformMorphism"}
# Relations in covering families and factorizations through image objects.
READABLE |= {"CategoryTheory.PreZeroHypercover.Relation", "CategoryTheory.Presieve.CoverByImageStructure"}
# Arrows of element categories, Karoubi envelopes and binary bicones.
READABLE |= {"CategoryTheory.Functor.Elements.Hom", "CategoryTheory.Idempotents.Karoubi.Hom",
             "CategoryTheory.Limits.BinaryBiconeMorphism"}
# Two-cells of the bicategory of adjunctions.
READABLE |= {"CategoryTheory.Bicategory.Adj.Hom₂"}
# Chosen kernel and cokernel data with a compatible image factorization.
READABLE |= {"CategoryTheory.Abelian.AbelianStruct"}
# Restricted span maps, chosen pullbacks and indexed bicone maps.
READABLE |= {"CategoryTheory.Span.Hom","CategoryTheory.ChosenPullbacks","CategoryTheory.Limits.BiconeMorphism"}
# Morphisms between three kinds of descent data over a family of arrows.
READABLE |= {"CategoryTheory.Pseudofunctor.DescentData.Hom","CategoryTheory.Pseudofunctor.DescentData'.Hom",
             "CategoryTheory.Pseudofunctor.DescentDataAsCoalgebra.Hom"}
# Maps in the categories of ring objects, central objects and monoidal functors.
READABLE |= {"CategoryTheory.RingObjCat.Hom","CategoryTheory.CommRingObjCat.Hom","CategoryTheory.Center.Hom",
             "CategoryTheory.LaxMonoidalFunctor.Hom","CategoryTheory.MonoidalCategory.DayFunctor.Hom"}
# Arrows and two-cells in the category of small categories.
READABLE |= {"CategoryTheory.Cat.Hom","CategoryTheory.Cat.Hom₂"}
# Morphisms between cones and between cocones, and pullback diagonals.
READABLE |= {"CategoryTheory.Limits.ConeMorphism", "CategoryTheory.Limits.CoconeMorphism",
             "CategoryTheory.Limits.ChosenPullback.Diagonal"}
# An internal equivalence relation with a universally effective quotient.
READABLE |= {"CategoryTheory.UniversallyEffectiveEquivalenceRelation"}
# Chosen small fibers of a functor, with specified inclusions.
READABLE |= {"HasFibers","HasFibers.Fib"}
# Arrows of induced categories and category codes with a cardinal bound.
READABLE |= {"CategoryTheory.InducedCategory.Hom","CategoryTheory.SmallCategoryCardinalLT"}
# Products, coproducts and maps between biproducts.
READABLE |= {"CategoryTheory.Limits.Fan","CategoryTheory.Limits.Cofan","CategoryTheory.Limits.BinaryFan","CategoryTheory.Limits.BinaryCofan","CategoryTheory.Limits.PushoutCocone","CategoryTheory.Limits.LimitBicone","CategoryTheory.Limits.BinaryBiproductData","CategoryTheory.Limits.IsWeakLimit"}
# Arrows of indexing categories and closures under chosen comparison objects.
READABLE |= {"CategoryTheory.Limits.WalkingParallelFamily.Hom","CategoryTheory.Pairwise.Hom",
             "CategoryTheory.Limits.WalkingMulticospan.Hom","CategoryTheory.Limits.WalkingMultispan.Hom",
             "CategoryTheory.Limits.WidePullbackShape.Hom","CategoryTheory.Limits.WidePushoutShape.Hom",
             "CategoryTheory.Limits.WalkingCospan.Hom","CategoryTheory.Limits.WalkingSpan.Hom",
             "CategoryTheory.Limits.WalkingParallelPairHom","CategoryTheory.Limits.WalkingReflexivePair.Hom",
             "CategoryTheory.IsFiltered.filteredClosure","CategoryTheory.IsCofiltered.cofilteredClosure"}
# Comma objects with morphism properties, full subcategories and descent.
READABLE |= {"CategoryTheory.MorphismProperty.Comma","CategoryTheory.MorphismProperty.Under",
             "CategoryTheory.Functor.EssImageSubcategory","CategoryTheory.Functor.PartialLeftAdjointSource",
             "CategoryTheory.Functor.PartialRightAdjointSource","CategoryTheory.EffectiveEpiStruct"}
# Arrows over an object category, transformations between points and relations.
READABLE |= {"CategoryTheory.Pseudofunctor.Grothendieck.Hom","CategoryTheory.Pseudofunctor.CoGrothendieck.Hom",
             "CategoryTheory.GrothendieckTopology.Point.Hom","CategoryTheory.CatEnrichedOrdinary.Hom",
             "CategoryTheory.RelCat.Hom"}
# Chosen homology presentations and comparison maps of short complexes.
READABLE |= {"CategoryTheory.ShortComplex.Hom","CategoryTheory.ShortComplex.HomotopyEquiv",
             "CategoryTheory.ShortComplex.LeftHomologyData","CategoryTheory.ShortComplex.RightHomologyData"}
# Bundled groupoids and arrows in the free groupoid of a category.
READABLE |= {"CategoryTheory.Grpd","CategoryTheory.SmallGroupoid","CategoryTheory.FreeGroupoid.homRel",
             "CategoryTheory.Quotient.Hom","CategoryTheory.Bicategory.Comonad","CategoryTheory.Bicategory.Adj.Hom"}
# Chosen lifting arrows and transfinite compositions with a morphism property.
READABLE |= {"CategoryTheory.HasLiftingProperty.transfiniteComposition.SqStruct",
             "CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape"}
# Morphisms between spectral objects of a pretriangulated category.
READABLE |= {"CategoryTheory.Triangulated.SpectralObject.Hom"}
# Filtrations indexed by a small category and graded enriched transformations.
READABLE |= {"CategoryTheory.Filtration","CategoryTheory.GradedNatTrans"}
# Bifunctors with signed integral shift comparisons.
READABLE |= {"CategoryTheory.Functor.CommShift₂Int"}
# Arrows of comma categories and homotopies of squares.
READABLE |= {"CategoryTheory.Arrow.Hom","CategoryTheory.Over.Hom","CategoryTheory.Under.Hom",
             "CategoryTheory.StructuredArrow.Hom","CategoryTheory.CostructuredArrow.Hom"}
# Quivers with chosen loops, simplicial splittings and homotopies.
READABLE |= {"CategoryTheory.Quiv","CategoryTheory.ReflQuiv","CategoryTheory.SimplicialObject.Splitting",
             "CategoryTheory.SimplicialObject.Homotopy","CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy"}
# Convolution of arrows from a comonoid to a monoid.
READABLE |= {"CategoryTheory.Conv"}
# Refinements and parallel pairs in the reflection construction.
READABLE |= {"CategoryTheory.Sieve.BindStruct","CategoryTheory.Precoverage.ZeroHypercover.Hom",
             "CategoryTheory.OrthogonalReflection.D₂"}
# Chosen ends and coends, localization data and radicals.
READABLE |= {"CategoryTheory.Limits.ChosenEnds","CategoryTheory.Limits.ChosenCoends",
             "CategoryTheory.Abelian.Radical","CategoryTheory.Localization.StrictUniversalPropertyFixedTarget",
             "CategoryTheory.Localization.Construction.relations","CategoryTheory.MorphismProperty.multiplicativeClosure'"}
# Large targets in universal properties and finite-row spectral sequences.
READABLE |= {"CategoryTheory.LargeCategory","CategoryTheory.LargeGroupoid",
             "CategoryTheory.E₂CohomologicalSpectralSequenceFin"}
# Differential maps in module categories with a chosen shift.
READABLE |= {"CategoryTheory.DifferentialObject.HomSubtype"}
# Dold-Kan components in an arbitrary small preadditive category.
READABLE |= {"AlgebraicTopology.DoldKan.MorphComponents"}
# Order categories, with the underlying structure-preserving maps used for pointwise equality.
READABLE |= {"FinBddDistLat.Hom.hom'", "Preord.Hom", "Preord.Hom.hom'", "PartOrd.Hom", "PartOrd.Hom.hom'", "PartOrdEmb.Hom", "PartOrdEmb.Hom.hom'", "Lat.Hom", "Lat.Hom.hom'", "DistLat.Hom", "DistLat.Hom.hom'", "BddOrd.Hom", "BddOrd.Hom.hom'", "BddLat.Hom", "BddLat.Hom.hom'", "BddDistLat.Hom", "BddDistLat.Hom.hom'", "BoolAlg.Hom", "BoolAlg.Hom.hom'", "HeytAlg.Hom", "HeytAlg.Hom.hom'", "Frm.Hom", "Frm.Hom.hom'", "LinOrd.Hom", "LinOrd.Hom.hom'"}
# Categorical arrows and the actual pointwise maps used in the comparisons.
READABLE |= {"HasCardinalLT.Set", "Pointed.Hom","Pointed.Hom.toFun","Bipointed.Hom","Bipointed.Hom.toFun","Bipointed.HomSubtype","TypeCat.Hom.hom'","Action.HomSubtype","Bicategory.Opposite.Hom2","Bicategory.Opposite.Hom2.unop2"}
# Underlying arrows and the actual generating relation for the free groupoid.
READABLE |= {"TopModuleCat.Hom.hom'", "Bimod.Hom.hom", "Quiver.FreeGroupoid.redStep"}
# Ambient actions and distinguished points of actual bundled objects.
READABLE |= {"Bimod.actLeft","Bimod.actRight","Bipointed.X","Bipointed.toProd","TwoP.X","TwoP.toTwoPointing"}
# Arbitrary concrete categories with a forgetful functor to spaces.
READABLE |= {"DiscreteContAction"}
# The two genuine bounded-below full subcategories.
READABLE |= {"CochainComplex.Plus","DerivedCategory.Plus"}
# The factor map out of a universal derivation.
READABLE |= {"PresheafOfModulesOfCommRing.Derivation.Universal.desc"}
# Explicit disjoint-sum encodings for indexing category vertices.
READABLE |= {"CategoryTheory.Pairwise.proxyType","CategoryTheory.Limits.WalkingMultispan.proxyType","CategoryTheory.Limits.WalkingMulticospan.proxyType"}
# Tagging the two alphabets by the injections into their disjoint sum.
READABLE |= {"Symbol.proxyType"}
DEVICE_OF = {h: d for d, hs in DEVICES.items() for h in hs.split()}

STATUS_KEPT = {"done", "stuck", "skip"}  # recorded by work on the ledger; survive a new run

RECIPE = {
    "class-prop": "kindAdj in Leanify/Library/Types.lean (+ a row of its class table)",
    "class-data": "kindOf / kindOver in Leanify/Library/Types.lean (+ a row of its class table)",
    "pred": "an adjective or relation: a constant whose meaning is the Mathlib declaration",
    "func": "a constant (function or number) whose meaning is the Mathlib declaration",
    "method": "a constant of the field types, written for every type with the class",
    "type": "add a typed noun and operations in the relevant vocabulary field",
}

# (`module` is never empty: it ends the line, so no line ends in a tab)
COLUMNS = ["rank", "status", "shape", "name", "note", "phrase", "curated", "uses",
           "classes", "classes_missing", "needs", "neighbour", "field", "sig", "doc", "module"]


def run_lean():
    os.makedirs(RAW, exist_ok=True)
    subprocess.run(["lake", "build", "mathlibgap", "glossary"], cwd=ROOT, check=True)
    check = os.path.join(ROOT, "tests", "ModelsCheck", "Check.lean")
    with open(check, "w", encoding="utf-8", newline="\n") as f:
        subprocess.run(["lake", "exe", "glossary", "--models"], cwd=ROOT, check=True, stdout=f)
    # (`lake exe` gives the program the search path of the packages, on every platform)
    subprocess.run(["lake", "exe", "mathlibgap", "leanify", check,
                    os.path.join(RAW, "leanify.jsonl")], cwd=ROOT, check=True)
    subprocess.run(["lake", "exe", "mathlibgap", "mathlib", os.path.join(RAW, "mathlib.jsonl")],
                   cwd=ROOT, check=True)


def cut(s, n):
    return s if len(s) <= n else s[:n - 1] + "…"


def read_jsonl(path):
    with open(path, encoding="utf-8") as f:
        return [json.loads(line) for line in f if line.strip()]


def curated_lists():
    """name -> (list, phrase, section) from Mathlib's undergraduate list and overview."""
    import yaml
    out = {}
    for list_name in ("undergrad", "overview"):
        path = os.path.join(MATHLIB, "docs", list_name + ".yaml")
        if not os.path.exists(path):
            continue

        def walk(x, trail):
            if isinstance(x, dict):
                for k, v in x.items():
                    walk(v, trail + [str(k)])
            elif isinstance(x, list):
                for v in x:
                    walk(v, trail)
            elif isinstance(x, str) and x and "://" not in x:
                out.setdefault(x.strip(), (list_name, trail[-1], " / ".join(trail[:-1])))
        with open(path, encoding="utf-8") as f:
            walk(yaml.safe_load(f), [])
    return out


def implied(known, rows, classes):
    """The classes that the known ones give: a parent of a class (`CommRing.toCommSemiring`)
    or an instance from one class to another (`Field.toEuclideanDomain`) gives its result."""
    edges = collections.defaultdict(set)
    for r in rows:
        sh = r["shape"]
        head = sh.get("resultHead", "")
        cls = sh.get("classes", [])
        if head in classes and len(cls) == 1 and cls[0] in classes and cls[0] != head:
            if all(a == "hyp" or set(a) <= {"#", "Type"} for a in sh.get("args", [])):
                edges[cls[0]].add(head)
    out = set(known)
    todo = list(known)
    while todo:
        c = todo.pop()
        for d in edges[c]:
            if d not in out:
                out.add(d)
                todo.append(d)
    return out


def last(name):
    return name.rsplit(".", 1)[-1]


def classify(row, classes):
    """The shape of a row, or None for what is not an object (instances, parents of classes)."""
    sh = row["shape"]
    if "error" in sh:
        return None
    kind = row["kind"]
    result_head = sh.get("resultHead", "")
    if last(row["name"]).startswith("inst"):
        return None
    if row.get("projOf") == "class":
        if result_head in classes:   # `Ring.toSemiring`: a parent of a class
            return None
        if sh.get("resultIsSort") and sh.get("result") != ["Prop"]:
            return "type"            # `Quiver.Hom`: a type of the class
        return "method"
    if row.get("projOf") == "structure":
        return "type"   # a field of a structure: comes with the structure
    if kind == "class":
        return "class-prop" if sh.get("result") == ["Prop"] else "class-data"
    if kind in ("structure", "inductive"):
        return "pred" if sh.get("result") == ["Prop"] else "type"
    # definitions
    if result_head in classes or result_head == "Decidable":
        return None   # an instance or a construction of one
    if sh.get("resultIsSort"):
        return "pred" if sh.get("result") == ["Prop"] else "type"
    return "func"


def main():
    if "--reuse" not in sys.argv:
        run_lean()
    rows = read_jsonl(os.path.join(RAW, "mathlib.jsonl"))
    leanify = {r["name"]: r for r in read_jsonl(os.path.join(RAW, "leanify.jsonl"))}
    # a phrase whose meaning is the article's own definition of a notion of Mathlib says so
    # in the glossary (`Mathlib \`Int.ModEq\``): its notion counts as covered too
    names = {r["name"] for r in rows}
    with open(os.path.join(ROOT, "docs", "glossary.md"), encoding="utf-8") as f:
        for m in re.finditer(r"Mathlib(?:['’]s)? `([A-Za-z][A-Za-z0-9_.']*)", f.read()):
            n = m.group(1).rstrip(".")
            if n in names and n not in leanify:
                leanify[n] = {"name": n, "field": "glossary", "via": ""}
    curated = curated_lists()
    # the classes: Mathlib's, and the ones of Lean's core that an instance argument names (`Mul`)
    classes = {r["name"] for r in rows if r["kind"] == "class"}
    for r in rows:
        classes.update(r["shape"].get("classes", []))
    known_classes = implied({c for c in leanify if c in classes}, rows, classes)
    by_name = {r["name"]: r for r in rows}

    # the nearest covered object: in the same module, else in the same folder
    covered_in = collections.defaultdict(list)
    for r in rows:
        if r["name"] in leanify:
            mod = r["module"]
            covered_in[mod].append(r)
            covered_in[mod.rsplit(".", 1)[0]].append(r)

    def neighbour(r):
        for key in (r["module"], r["module"].rsplit(".", 1)[0]):
            cands = covered_in.get(key)
            if cands:
                best = max(cands, key=lambda c: c["uses"])
                return best["name"], leanify[best["name"]]["field"]
        return "", ""

    old = {}
    if os.path.exists(LEDGER):
        with open(LEDGER, encoding="utf-8") as f:
            for o in csv.DictReader(f, delimiter="\t"):
                old[o["name"]] = o

    counts = collections.Counter()          # (shape, status)
    folders = collections.defaultdict(collections.Counter)
    needs_all = collections.Counter()       # rows that need the type
    needs_only = collections.Counter()      # rows that need the type and nothing else
    ledger = []
    technical = []
    for r in rows:
        shape = classify(r, classes)
        name = r["name"]
        folder = ".".join(r["module"].split(".")[:2])
        if shape is None:
            counts[("not an object", "excluded")] += 1
            continue
        if name in leanify:
            counts[(shape, "covered")] += 1
            folders[folder]["covered"] += 1
            continue
        sh = r["shape"]
        heads = set()
        for a in sh.get("args", []):
            if a != "hyp":
                heads.update(a)
        if shape in ("pred", "func", "method"):
            heads.update(sh.get("result", []))
        needs = sorted(h for h in heads if h not in READABLE and h != name)
        if shape == "type":
            status = "blocked"
            needs = sorted(set(needs) | {name if r.get("projOf") != "structure" else name.rsplit(".", 1)[0]})
        else:
            # Older inventories lack guard information. Keep these blocked until
            # the next extraction confirms the head occurs only as a hypothesis.
            guards = RESTRICTIONS.intersection(sh.get("guards", ()))
            real = [h for h in needs if h not in DEVICE_OF and h not in guards]
            status = "blocked" if real else "open"
            if not real and needs:
                needs = [f"via:section on a restricted domain({h})" if h in guards
                         else f"via:{DEVICE_OF[h]}({h})" for h in needs]
        # Keep handwritten decisions in the ledger. Only an environment check
        # can move an unmarked row out of the mathematical work queue.
        prev = old.get(name)
        reason = "generated" if r.get("inductiveHelper") else r.get("implementationKind")
        if reason in ("generated", "unsafe", "metaprogram") and not (prev and
                (prev.get("status") in STATUS_KEPT or prev.get("note"))):
            technical.append((name, status, reason, r["module"]))
            counts[(reason, status)] += 1
            continue
        note = ""
        if prev:
            note = prev.get("note", "")
            if prev.get("status") in STATUS_KEPT:
                status = prev["status"]
        if status == "blocked":
            for n in needs:
                if not n.startswith("via:"):
                    needs_all[n] += 1
            if len(needs) == 1 and not needs[0].startswith("via:"):
                needs_only[needs[0]] += 1
        counts[(shape, status)] += 1
        folders[folder][status] += 1
        cur = curated.get(name)
        missing = [c for c in sh.get("classes", []) if c not in known_classes]
        nb, field = neighbour(r)
        ledger.append({
            "status": status, "shape": shape, "name": name,
            "phrase": cur[1] if cur else "", "curated": cur[0] if cur else "",
            "uses": r["uses"], "module": r["module"],
            "classes": " ".join(sh.get("classes", [])), "classes_missing": " ".join(missing),
            "needs": " ".join(needs), "neighbour": nb, "field": field,
            "sig": cut(sh.get("sig", ""), 200), "doc": cut(r["doc"], 200), "note": note,
        })

    weight = {"undergrad": 2, "overview": 1, "": 0}
    ledger.sort(key=lambda x: (x["status"] != "open", -weight[x["curated"]],
                               x["classes_missing"] != "", -x["uses"], x["name"]))
    rank = 0
    for x in ledger:
        if x["status"] == "open":
            rank += 1
            x["rank"] = rank
        else:
            x["rank"] = ""

    # the ledger keeps the rows that can be worked on, and the ones that work has marked; the
    # blocked rows are regenerated with every run and stay with the raw data
    os.makedirs(os.path.dirname(LEDGER), exist_ok=True)
    for path, part in ((LEDGER, [x for x in ledger if x["status"] != "blocked"]),
                       (BLOCKED, [x for x in ledger if x["status"] == "blocked"])):
        with open(path, "w", encoding="utf-8", newline="") as f:
            w = csv.DictWriter(f, fieldnames=COLUMNS, delimiter="\t", lineterminator="\n",
                               quoting=csv.QUOTE_MINIMAL)
            w.writeheader()
            for x in part:
                w.writerow({k: str(x[k]).replace("\t", " ").replace("\n", " ") for k in COLUMNS})

    # Preserve the unfiltered result for a like-for-like comparison.
    with open(os.path.join(os.path.dirname(BLOCKED), "technical.tsv"), "w",
              encoding="utf-8", newline="") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(["name", "unfiltered_status", "reason", "module"])
        writer.writerows(sorted(technical))

    # the curated lists
    cur_rows = collections.defaultdict(collections.Counter)
    in_ledger = {x["name"]: x["status"] for x in ledger}
    for name, (lst, _, _) in curated.items():
        if name in leanify:
            cur_rows[lst]["covered"] += 1
        elif name in in_ledger:
            cur_rows[lst][in_ledger[name]] += 1
        elif name in by_name:
            cur_rows[lst]["not an object (instance)"] += 1
        else:
            cur_rows[lst]["theorem, or not found"] += 1

    write_summary(counts, folders, needs_all, needs_only, cur_rows, ledger, len(rows),
                  len(leanify), known_classes)
    n_led = sum(1 for x in ledger if x["status"] != "blocked")
    print(f"wrote {LEDGER} ({n_led} rows), {BLOCKED} ({len(ledger) - n_led} rows) and {SUMMARY}")


def write_summary(counts, folders, needs_all, needs_only, cur_rows, ledger, n_rows, n_cov,
                  known_classes):
    shapes = ["class-prop", "class-data", "pred", "func", "method", "type"]
    statuses = ["covered", "open", "blocked", "done", "stuck", "skip"]
    L = []
    L.append("# What Mathlib has and the vocabulary does not")
    L.append("")
    L.append("Generated by `python scripts/mathlib_gap.py`; do not edit by hand. The ledger is")
    L.append("[`mathlib-gap/ledger.tsv`](../mathlib-gap/ledger.tsv), one row per object of Mathlib")
    L.append("that the vocabulary does not mean yet. How a row is worked on is in")
    L.append("[mathlib-gap/README.md](../mathlib-gap/README.md).")
    L.append("")
    L.append(f"Mathlib's mathematical folders have {n_rows} definitions, structures, classes and")
    L.append(f"inductive types; the vocabulary means {n_cov} declarations of Mathlib (with the")
    L.append("ones that its own definitions are made of).")
    L.append("")
    L.append("## By shape")
    L.append("")
    L.append("| Shape | " + " | ".join(statuses) + " | recipe |")
    L.append("| --- | " + " | ".join("---:" for _ in statuses) + " | --- |")
    for s in shapes:
        L.append(f"| `{s}` | " + " | ".join(str(counts[(s, st)]) for st in statuses)
                 + f" | {RECIPE[s]} |")
    L.append("")
    L.append(f"Left out as not objects: {counts[('not an object', 'excluded')]} instances, parents")
    L.append("of classes and constructions of instances.")
    L.append("")
    blocked_types = counts[("type", "blocked")]
    reasons = ("generated", "metaprogram", "unsafe")
    extra_blocks = sum(counts[(r, "blocked")] for r in reasons)
    extra_open = sum(counts[(r, "open")] for r in reasons)
    blocked = sum(counts[(shape, "blocked")] for shape in shapes)
    if blocked:
        L.append(f"Of {blocked} blocked rows, {blocked - blocked_types} need a type before a function,")
        L.append(f"predicate, method or class can be added. The other {blocked_types} are types.")
    else:
        L.append("No mathematical rows remain blocked. Open rows still need vocabulary entries.")
    if extra_blocks or extra_open:
        L.append("")
        L.append("## Technical declarations outside the mathematical queue")
        L.append("")
        L.append("| Reason | Otherwise blocked | Otherwise open |")
        L.append("| --- | ---: | ---: |")
        for reason in reasons:
            L.append(f"| {reason} | {counts[(reason, 'blocked')]} | {counts[(reason, 'open')]} |")
        L.append("")
        L.append(f"Including these would give {blocked + extra_blocks} blocked rows and")
        L.append(f"{extra_open} additional open rows. See `.mathlib-gap/technical.tsv`.")
        L.append("Previously marked rows keep their decisions. None of these exclusions count as coverage.")
    L.append("")
    L.append("## By folder of Mathlib")
    L.append("")
    L.append("| Folder | covered | open | blocked |")
    L.append("| --- | ---: | ---: | ---: |")
    for fold, c in sorted(folders.items(), key=lambda kv: -(kv[1]["open"] + kv[1]["blocked"])):
        L.append(f"| `{fold}` | {c['covered']} | {c['open']} | {c['blocked']} |")
    L.append("")
    if needs_only:
        L.append("## What blocks most")
        L.append("")
        L.append("A type of an argument or result that the core does not read. *Alone*: the rows that")
        L.append("this type is the only thing missing for (they open once the core reads it).")
        L.append("")
        L.append("| Type | rows that need it | alone |")
        L.append("| --- | ---: | ---: |")
        for t, k in needs_only.most_common(40):
            L.append(f"| `{t}` | {needs_all[t]} | {k} |")
        L.append("")
    L.append("## Mathlib's curated lists")
    L.append("")
    L.append("The entries of `docs/undergrad.yaml` (the undergraduate curriculum) and")
    L.append("`docs/overview.yaml` (the overview of Mathlib), by what they are here.")
    L.append("")
    kinds = ["covered", "open", "blocked", "done", "stuck", "skip", "not an object (instance)",
             "theorem, or not found"]
    L.append("| List | " + " | ".join(kinds) + " |")
    L.append("| --- | " + " | ".join("---:" for _ in kinds) + " |")
    for lst in ("undergrad", "overview"):
        L.append(f"| {lst} | " + " | ".join(str(cur_rows[lst][k]) for k in kinds) + " |")
    L.append("")
    ready = sum(1 for x in ledger if x["status"] == "open" and not x["classes_missing"])
    L.append(f"Of the open rows, {ready} ask for no class that the vocabulary does not give.")
    L.append("")
    L.append("## The first open rows")
    L.append("")
    L.append("| Rank | Name | Shape | Phrase | Uses | Classes it needs first |")
    L.append("| ---: | --- | --- | --- | ---: | --- |")
    for x in [x for x in ledger if x["status"] == "open"][:50]:
        L.append(f"| {x['rank']} | `{x['name']}` | {x['shape']} | {x['phrase']} | {x['uses']} | "
                 + " ".join(f"`{c}`" for c in x["classes_missing"].split()) + " |")
    L.append("")
    with open(SUMMARY, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(L))


if __name__ == "__main__":
    main()
