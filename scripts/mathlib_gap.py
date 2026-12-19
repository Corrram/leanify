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
# JB850: Passing to closed and clopen sets.
# Constructor evidence
# JB849: Assembling an open chart.
# Constructor evidence
# JB848: Assembling a linear isometric equivalence.
# Constructor evidence
# JB847: Assembling an isometric equivalence.
# Constructor evidence
# JB846: Assembling a measurable equivalence.
# Constructor evidence
# JB845: Assembling a uniform equivalence.
# Constructor evidence
# JB844: Assembling a homeomorphism.
# Constructor evidence
# JB843: Restricting an isometry.
READABLE |= {"LinearIsometry.submoduleMap", "ContinuousLinearMap.restrict"}
# JB842: A subset of a disjoint sum, Distributing the lexicographic product.
READABLE |= {"Set.sumEquiv", "Prod.Lex.sumLexProdLexDistrib"}
# JB841: Removing an empty summand, Doubling a relation.
READABLE |= {"RelIso.emptySumLex", "RelIso.sumLexEmpty", "RelIso.sumLexCongr", "RelIso.mk", "RelEmbedding.mk"}
# JB840: Embedding a lexicographic sum, Embedding a disjoint sum.
READABLE |= {"RelEmbedding.sumLexInl", "RelEmbedding.sumLexInr", "RelEmbedding.sumLexMap", "RelEmbedding.sumLiftRelInl", "RelEmbedding.sumLiftRelInr", "RelEmbedding.sumLiftRelMap"}
# JB839: The cut before a point, The cut after a point.
READABLE |= {"OrderIso.sumLexIioIci", "RelIso.sumLexComplLeft", "OrderIso.sumLexIicIoi", "RelIso.sumLexComplRight"}
# JB838: Inserting the new top, Inserting the new bottom.
READABLE |= {"WithTop.insertTop", "WithBot.insertBot"}
# JB837: Extending an order automorphism by a top, Extending an order automorphism by a bottom.
READABLE |= {"OrderIso.withTopCongr", "OrderEmbedding.withTopMap", "OrderHom.withTopMap", "Equiv.withTopCongr", "OrderIso.withBotCongr", "OrderEmbedding.withBotMap", "OrderHom.withBotMap", "Equiv.withBotCongr"}
# JB836: Duality after adjoining a top, Duality after adjoining a bottom.
READABLE |= {"WithTop.ofDual", "WithTop.toDual", "WithTop.toDualBotEquiv", "WithTop.coeOrderHom", "Function.Embedding.coeWithTop", "WithBot.ofDual", "WithBot.toDual", "WithBot.toDualTopEquiv", "WithBot.coeOrderHom", "Function.Embedding.coeWithBot"}
# JB835: Away from the new top, Away from the new bottom.
READABLE |= {"WithTop.untopA", "Equiv.withTopSubtypeNe", "WithTop.subtypeOrderIso", "WithTop.recTopCoe", "WithBot.unbotA", "Equiv.withBotSubtypeNe", "WithBot.subtypeOrderIso", "WithBot.recBotCoe"}
# JB834: Arbitrary joins and meets, The two empty operations.
READABLE |= {"sSupHom.mk", "sInfHom.mk", "FrameHom.mk", "CompleteLatticeHom.mk"}
# JB833: Preserving joins and meets, Preserving the bounds.
READABLE |= {"SupHom.mk", "InfHom.mk", "LatticeHom.mk", "SupBotHom.mk", "InfTopHom.mk", "BoundedLatticeHom.mk", "TopHom.mk", "BotHom.mk"}
# JB832: The least fixed point, The greatest fixed point.
READABLE |= {"OrderHom.lfp", "OrderHom.gfp", "OrderHom.id", "OrderHom.ofClass", "OrderHom.mk"}
# JB831: The quadratic form of a bounded map, Positivity of the continuous operator.
READABLE |= {"ContinuousLinearMap.IsPositive", "ContinuousLinearMap.reApplyInnerSelf", "LinearMap.mkContinuous", "ContinuousLinearMap.mk"}
# JB830: A rank one formula, Factorization through the scalar field.
READABLE |= {"InnerProductSpace.rankOne", "ContinuousLinearMap.smulRight", "ContinuousLinearMap.toSpanSingleton", "innerₛₗ", "ContinuousLinearMap.toLinearMap₁₂"}
# JB829: A family of bounded operators, A single coordinate.
READABLE |= {"ContinuousLinearMap.pi", "ContinuousLinearMap.proj", "ContinuousLinearMap.single"}
# JB828: Components of a paired operator, Restrictions of a copairing.
READABLE |= {"ContinuousLinearMap.fst", "ContinuousLinearMap.snd", "ContinuousLinearMap.inl", "ContinuousLinearMap.inr", "ContinuousLinearMap.prod", "ContinuousLinearMap.prodMap", "ContinuousLinearMap.coprod"}
# JB827: Two complementary projections, Projection along the orthogonal complement.
READABLE |= {"Submodule.projectionL", "Submodule.projectionOntoL", "Submodule.orthogonalProjectionOnto"}
# JB826: The content of a trajectory cylinder, Projection of trajectory laws.
READABLE |= {"ProbabilityTheory.Kernel.trajContent"}
# JB825: Two real conditional distributions, Disintegration of a finite joint measure.
READABLE |= {"ProbabilityTheory.Kernel.condKernelUnitReal", "ProbabilityTheory.Kernel.condKernelUnitBorel"}
# JB824: A kernel from a countable table, Reading a row.
READABLE |= {"ProbabilityTheory.Kernel.ofFunOfCountable"}
# JB823: A decomposition into finite kernels, A uniform bound for one summand.
READABLE |= {"ProbabilityTheory.Kernel.bound", "ProbabilityTheory.Kernel.seq"}
# JB822: Choosing between two laws, The complementary branch.
READABLE |= {"ProbabilityTheory.Kernel.piecewise"}
# JB821: Transport of a Markov kernel, Events under transport.
READABLE |= {"ProbabilityTheory.Kernel.mapOfMeasurable"}
# JB820: A deterministic transition, Pulling back the identity kernel.
READABLE |= {"ProbabilityTheory.Kernel.deterministic", "ProbabilityTheory.Kernel.comap"}
# JB819: The identity kernel, Constant kernels.
READABLE |= {"ProbabilityTheory.Kernel.const", "ProbabilityTheory.Kernel.id"}
# JB818: Gluing a scalar product, Independence of the local lifts.
READABLE |= {"PresheafOfModules.Sheafify.SMulCandidate.mk'"}
# JB817: Restriction along a composite, Transport of module operations.
READABLE |= {"PresheafOfModulesOfCommRing.mk"}
# JB816: Recovery of a module morphism, The universal factorization.
READABLE |= {"PresheafOfModulesOfCommRing.Derivation'.Universal.mk"}
# JB815: Restriction of a differential, Products and base sections.
READABLE |= {"PresheafOfModulesOfCommRing.Derivation'.mk"}
# JB814: The relative Leibniz rule, Constant elements.
READABLE |= {"ModuleCat.Derivation.mk"}
# JB813: Choosing a representative of a fixed hull, Recovering a fixed hull.
READABLE |= {"PrimitiveSpectrum.gi"}
# JB812: The coequalizer comparison, Determining endomorphisms of the quotient.
READABLE |= {"AlgebraicGeometry.LocallyRingedSpace.coequalizerCoforkIsColimit"}
# JB811: Pullback of an open immersion, The underlying presheafed spaces.
READABLE |= {"AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.pullbackConeOfLeftIsLimit", "AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.pullbackConeOfLeftIsLimit"}
# JB810: The overlap in a gluing, Forgetting the local structure.
READABLE |= {"AlgebraicGeometry.LocallyRingedSpace.GlueData.vPullbackConeIsLimit", "AlgebraicGeometry.SheafedSpace.GlueData.vPullbackConeIsLimit", "AlgebraicGeometry.PresheafedSpace.GlueData.vPullbackConeIsLimit"}
# JB809: The Alexandrov cover comparison, Restriction on the cover.
READABLE |= {"Alexandrov.isLimit"}
# JB808: The pairwise cone comparison, The inverse comparison on cones.
READABLE |= {"TopCat.Presheaf.SheafConditionPairwiseIntersections.coneEquivUnitIso"}
# JB807: Sections on an empty open, Comparing the terminal objects.
READABLE |= {"TopCat.Sheaf.isTerminalOfEmpty", "TopCat.Sheaf.isTerminalOfEqEmpty"}
# JB806: A stalk at a specialization, A stalk outside the support closure.
READABLE |= {"skyscraperPresheafCocone", "skyscraperPresheafCoconeOfSpecializes", "skyscraperPresheafCoconeIsColimitOfSpecializes", "skyscraperPresheafCoconeIsColimitOfNotSpecializes"}
# JB805: A chosen chart at a point, Membership in the atlas.
READABLE |= {"FiberBundle.trivializationAt'", "FiberBundle.trivializationAtlas'"}
# JB804: The ring of integers of a valued copy, Ring operations under the comparison.
READABLE |= {"NumberField.RingOfIntegers.withValEquiv"}
# JB803: Weights under a Cartan correspondence, Coweights under the correspondence.
READABLE |= {"RootPairing.Base.equivOfCartanMatrixEq"}
# JB802: Distributing tensor products of forms, Vector-valued quadratic maps.
READABLE |= {"QuadraticForm.tensorDistrib", "QuadraticMap.tensorDistrib"}
# JB801: The Clifford algebra of a product, A change of variables in a quadratic form.
READABLE |= {"CliffordAlgebra.prodEquiv", "QuadraticMap.isometryEquivOfCompLinearEquiv"}
# JB800: Two constructions of the diagonal inverses, Checking the inverse equations.
READABLE |= {"Matrix.invertibleOfFromBlocksZero₁₂Invertible", "Matrix.invertibleOfFromBlocksZero₂₁Invertible"}
# JB799: Transfer of a countable cover, Conditions on the transferred sets.
READABLE |= {"MeasureTheory.Measure.FiniteSpanningSetsIn.mono'"}
# JB798: An open set from its inducing extension, The two neighborhood adjunctions.
READABLE |= {"Topology.IsInducing.opensGI", "Topology.IsInducing.adjunctionNhds", "Topology.IsOpenEmbedding.adjunctionNhds", "IsOpenMap.adjunctionNhds"}
# JB797: A measurable structure from its measurable sets, A diffeology from its plots.
READABLE |= {"MeasurableSpace.giGenerateFrom", "DiffeologicalSpace.giGenerateFrom"}
# JB796: Projective subspaces from points, Recovery by algebraic annihilators.
READABLE |= {"Projectivization.Subspace.gi", "Subspace.dualAnnihilatorGci"}
# JB795: A subspace from its carrier, Affine spans and injective images.
READABLE |= {"Submodule.gi", "AffineSubspace.gi", "AffineSubspace.gciMapComap"}
# JB794: The inverse for products of homotopy categories, Identities in each variable.
READABLE |= {"SSet.Truncated.HomotopyCategory.BinaryProduct.curriedInverse"}
# JB793: The inner face of a chosen filler, The two outer faces.
READABLE |= {"SSet.Truncated.Edge.compStruct"}
# JB792: Pointed simplices in the opposite simplicial set, Faces after transfer.
READABLE |= {"SSet.PtSimplex.opEquiv"}
# JB791: Restriction of a truncated path, Vertices and edges in the interval.
READABLE |= {"SSet.Truncated.Path.interval", "SSet.Truncated.Path.map"}
# JB790: Cocones from the inner horns of a tetrahedron, Comparing the two inner faces.
READABLE |= {"SSet.horn₃₁.desc.multicofork", "SSet.horn₃₂.desc.multicofork"}
# JB789: The lift from a Segal cone, The limit at one simplex.
READABLE |= {"SSet.StrictSegal.isPointwiseRightKanExtension", "SSet.StrictSegal.isPointwiseRightKanExtensionAt"}
# JB788: A simplex with prescribed spine, Inverting the spine map.
READABLE |= {"SSet.StrictSegalCore.spineToSimplex", "SSet.StrictSegalCore.spineToSimplexAux", "SSet.StrictSegal.spineEquiv"}
# JB787: Deleting the initial vertex, Restoring the original partitions.
READABLE |= {"OrderedFinpartition.extend", "OrderedFinpartition.eraseLeft", "OrderedFinpartition.eraseMiddle"}
# JB786: The short roots in an embedded system of type $G_2$, The long roots.
READABLE |= {"RootPairing.EmbeddedG2.shortAddLong", "RootPairing.EmbeddedG2.twoShortAddLong", "RootPairing.EmbeddedG2.threeShortAddLong", "RootPairing.EmbeddedG2.threeShortAddTwoLong"}
# JB785: A product of relative homotopies, Forgetting the relative condition.
READABLE |= {"ContinuousMap.HomotopyRel.pi", "ContinuousMap.HomotopyRel.prod", "ContinuousMap.Homotopy.prod"}
# JB784: Mapping a homotopy of paths, Replacing endpoints and reversing paths.
READABLE |= {"Path.Homotopy.map", "Path.Homotopy.symm₂", "Path.Homotopy.pathCast"}
# JB783: A linear rule on test functions, Continuity from the compact stages.
READABLE |= {"TestFunction.mkCLM", "TestFunction.limitCLM"}
# JB782: Operators controlled by test function seminorms, Increasing the allowed support.
READABLE |= {"ContDiffMapSupportedIn.monoLM", "ContDiffMapSupportedIn.mkCLM", "ContDiffMapSupportedIn.mkCLMtoNormedSpace"}
# JB781: A partial linear map on a span, Gluing compatible maps and recovering a graph.
READABLE |= {"LinearPMap.mkSpanSingleton", "LinearPMap.mkSpanSingleton'", "LinearPMap.sup", "Submodule.toLinearPMap"}
# JB780: A functional from tensor generators, Tensor coefficients and operations.
READABLE |= {"PiTensorProduct.Eqv", "PiTensorProduct.liftAddHom", "PiTensorProduct.piTensorHomMapFun₂"}
# JB779: The face selected by a horn index, Uniqueness of the pairing index.
READABLE |= {"SSet.prodStdSimplex.pairingCore.IsIndex", "SSet.prodStdSimplex.pairingCore.IsIndex.δ"}
# JB778: Isomorphisms and homeomorphisms of compact spaces, Concrete limits and coproducts.
READABLE |= {"CompHausLike.HasExplicitPullback", "CompHausLike.HasExplicitFiniteCoproduct", "CompHausLike.isoEquivHomeo"}
# JB777: The terminal right extension, Restriction to the truncated simplex category.
READABLE |= {"CategoryTheory.SimplicialObject.Truncated.rightExtensionInclusion", "CategoryTheory.SimplicialObject.IsCoskeletal.isUniversalOfIsRightKanExtension"}
# JB776: The augmented Čech nerve adjunction, The augmented Čech conerve adjunction.
READABLE |= {"CategoryTheory.SimplicialObject.cechNerveAdjunction", "CategoryTheory.CosimplicialObject.cechConerveAdjunction"}
# JB775: A wide pullback over the terminal object, The Čech nerve of the terminal map.
READABLE |= {"CategoryTheory.CechNerveTerminalFrom.wideCospan.limitIsoPi", "CategoryTheory.CechNerveTerminalFrom.wideCospan.limitCone", "CategoryTheory.CechNerveTerminalFrom.iso"}
# JB774: The counit of the quasicategory comparison, Identities under the comparison.
READABLE |= {"SSet.QCat.forgetEnrichment.equiv"}
# JB773: The simplicial nerve, Simplicial mapping objects.
READABLE |= {"CategoryTheory.SimplicialCategory.sHomComp", "CategoryTheory.SimplicialCategory.sHomFunctor", "CategoryTheory.SimplicialNerve"}
# JB772: Thickening a monotone map, Composition in simplicial thickenings.
READABLE |= {"CategoryTheory.SimplicialThickening.functor", "CategoryTheory.SimplicialThickening.functorMap", "CategoryTheory.SimplicialThickening.compFunctor"}
# JB771: Left homotopies in a full subcategory, Right homotopies in a full subcategory.
READABLE |= {"HomotopicalAlgebra.Precylinder.LeftHomotopy.fullSubcategoryEquiv", "HomotopicalAlgebra.PrepathObject.RightHomotopy.fullSubcategoryEquiv"}
# JB770: Restriction of localization to cofibrant objects, Restriction to fibrant objects.
READABLE |= {"HomotopicalAlgebra.CofibrantObject.HoCat.toHoCatCompToLocalizationIso", "HomotopicalAlgebra.FibrantObject.HoCat.toHoCatCompToLocalizationIso"}
# JB769: Resolution and the fibrant quotient, Comparing a fibrant object with its resolution.
READABLE |= {"HomotopicalAlgebra.FibrantObject.toHoCatLocalizerMorphism", "HomotopicalAlgebra.FibrantObject.HoCat.localizerMorphismResolution", "HomotopicalAlgebra.FibrantObject.HoCat.ιCompResolutionNatTrans"}
# JB768: Factoring through the bifibrant homotopy category, Values of the lifted composite.
READABLE |= {"HomotopicalAlgebra.BifibrantObject.strictUniversalPropertyFixedTargetToHoCat"}
# JB767: Arrows of the bifibrant homotopy category, Recovery of homotopy classes.
READABLE |= {"HomotopicalAlgebra.BifibrantObject.HoCat.homEquivLeft", "HomotopicalAlgebra.BifibrantObject.HoCat.homEquivRight"}
# JB766: Two homotopy classes of a morphism, Evaluation on representatives.
READABLE |= {"HomotopicalAlgebra.leftHomotopyClassToHom", "HomotopicalAlgebra.rightHomotopyClassToHom"}
# JB765: A homotopy of maps of pairs, The homotopy axiom and absolute homology.
READABLE |= {"TopPair.HomologyPretheory.IsHomotopyInvariant", "TopPair.HomologyPretheory.isHomotopyInvariant", "TopPair.HomologyPretheory.hFunctor", "TopPair.HomologyPretheory.hₚFunctor"}
# JB764: Simplices of a product as chains in a grid, Comparison of the simplicial sets.
READABLE |= {"SSet.prodStdSimplex.isoNerve"}
# JB763: The standard prism filtration, Intersections of maximal simplices.
READABLE |= {"SSet.prodStdSimplex₁.filtration", "SSet.prodStdSimplex₁.intersectionNondeg"}
# JB762: A complex containing every vertex, Images of faces under a labelling.
READABLE |= {"PreAbstractSimplicialComplex.map", "PreAbstractSimplicialComplex.toAbstractSimplicialComplex"}
# JB761: Prepending the initial vertex, The extra degeneracy of a standard simplex.
READABLE |= {"SSet.Augmented.StandardSimplex.shift", "SSet.Augmented.StandardSimplex.extraDegeneracy", "CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy.homotopy.h"}
# JB760: Augmenting the alternating face complex, Positive degrees and boundaries.
READABLE |= {"AlgebraicTopology.AlternatingFaceMapComplex.ε"}
# JB759: A summand of denormalization, Termwise face maps.
READABLE |= {"AlgebraicTopology.DoldKan.Γ₀.Obj.summand"}
# JB758: The null homotopic degeneracy operator, The shape of the homotopy.
READABLE |= {"AlgebraicTopology.DoldKan.c", "AlgebraicTopology.DoldKan.homotopyHσToZero"}
# JB757: Reconstruction of a simplicial abelian group, Passing to retracts.
READABLE |= {"AlgebraicTopology.DoldKan.Γ₂N₁", "AlgebraicTopology.DoldKan.Γ₂N₁.natTrans", "AlgebraicTopology.DoldKan.Γ₂N₂", "AlgebraicTopology.DoldKan.Γ₂N₂.natTrans", "AlgebraicTopology.DoldKan.Γ₂N₂ToKaroubiIso"}
# JB756: Reconstructing the identity from components, Composition of components.
READABLE |= {"AlgebraicTopology.DoldKan.MorphComponents.id", "AlgebraicTopology.DoldKan.MorphComponents.preComp", "AlgebraicTopology.DoldKan.MorphComponents.postComp", "AlgebraicTopology.DoldKan.MorphComponents.φ"}
# JB755: The identity on an ordinal sum, Composition on ordinal sums.
READABLE |= {"AugmentedSimplexCategory.tensorHomOf"}
# JB754: Degeneracies in a truncation, Lifting opposite maps.
READABLE |= {"SimplexCategory.Truncated.σ", "SimplexCategory.Truncated.inclusion.fullyFaithful"}
# JB753: Dimensions of the dual intervals, Contravariance of interval maps.
READABLE |= {"SimplexCategory.II"}
# JB752: Two sections of a degeneracy, Generating edges.
READABLE |= {"FreeSimplexQuiver.δ", "FreeSimplexQuiver.σ"}
# JB751: A tower of cell attachments, Passing to a morphism property.
READABLE |= {"HomotopicalAlgebra.RelativeCellComplex.transfiniteCompositionOfShape", "HomotopicalAlgebra.RelativeCellComplex.transfiniteCompositionOfShape'"}
# JB750: Reindexing the attached cells, Transport along an arrow isomorphism.
READABLE |= {"HomotopicalAlgebra.AttachCells.ofArrowIso", "HomotopicalAlgebra.AttachCells.reindex", "HomotopicalAlgebra.AttachCells.reindexCellTypes"}
# JB749: Simplicial chains under the identity coefficient functor, The alternating face map comparison.
READABLE |= {"SSet.chainComplexFunctorObjCompMapIso", "AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso"}
# JB748: Simplicial homology with abelian coefficients, Functoriality in a fixed degree.
READABLE |= {"SSet.homologyFunctor"}
# JB747: The fundamental groupoid of a point, Identities under the point equivalence.
READABLE |= {"FundamentalGroupoid.punitEquivDiscretePUnit"}
# JB746: Base point change in the fundamental group, Inverse base point transport.
READABLE |= {"FundamentalGroup.fundamentalGroupMulEquivOfPathConnected"}
# JB745: The unit of the simplicial chain adjunction, The singular chain adjunction.
READABLE |= {"SSet.chainComplexFunctorAdjunction", "AlgebraicTopology.singularChainComplexFunctorAdjunction"}
# JB744: Zeroth singular homology of a totally disconnected space, Vanishing in positive degrees.
READABLE |= {"AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace"}
# JB743: A homotopy on singular chains, Homotopy invariance of singular homology.
READABLE |= {"TopCat.Homotopy.singularChainComplexFunctorObjMap"}
# JB742: Projecting zero chains onto components, The zeroth simplicial homology isomorphism.
READABLE |= {"SSet.π₀.fromChainComplexXZero", "SSet.homologyData₀", "SSet.homology₀Iso"}
# JB741: The zeroth singular homology augmentation, The inverse component isomorphism.
READABLE |= {"TopCat.singularHomology₀Iso", "TopCat.singularHomology₀ε"}
# JB740: Maps relative to empty subcomplexes, From simplicial homotopies to chain homotopies.
READABLE |= {"SSet.RelativeMorphism.botEquiv", "SSet.Homotopy.toSimplicialObjectHomotopy", "SSet.Homotopy.chainComplexMap", "CategoryTheory.SimplicialObject.Homotopy.sSetChainComplexMap"}
# JB739: Reassociating three truncated simplicial sets, The inverse associativity comparison.
READABLE |= {"SSet.Truncated.HomotopyCategory.BinaryProduct.associativityIso", "SSet.Truncated.HomotopyCategory.BinaryProduct.associativity'Iso"}
# JB738: A truncated simplicial set with a unique vertex, The terminal homotopy category.
READABLE |= {"SSet.Truncated.HomotopyCategory.isoTerminal", "SSet.Truncated.HomotopyCategory.isTerminal"}
# JB737: A left identity witness for truncated edges, Constant edges and simplicial maps.
READABLE |= {"SSet.Truncated.Edge.mk'", "SSet.Truncated.Edge.CompStruct.idComp", "SSet.Truncated.Edge.CompStruct.idCompId", "SSet.Truncated.Edge.CompStruct.map"}
# JB736: The pushout product of simplicial inclusions, The two canonical inclusions.
READABLE |= {"SSet.Subcomplex.unionProd.pushoutObjObj"}
# JB735: The simplicial circle as an interval quotient, Descent to the simplicial circle.
READABLE |= {"SSet.S1"}
# JB734: A cover of a simplicial subcomplex, Order of the overlap indices.
READABLE |= {"SSet.Subcomplex.MulticoequalizerDiagram"}
# JB733: A union of two subcomplexes, The associated pushout square.
READABLE |= {"SSet.Subcomplex.BicartSq"}
# JB732: Restricting a bundle chart before lifting, Recovery in a restricted chart.
READABLE |= {"Bundle.Trivialization.preimageHomeomorph_symm_apply.aux", "Bundle.Trivialization.sourceHomeomorphBaseSetProd_symm_apply.aux"}
# JB731: Transporting an observable to the upper topology, Agreement with the lower topology copy.
READABLE |= {"Topology.WithUpperSet.rec", "Topology.WithLowerSet.rec"}
# JB730: The unique projection to a point, Initial and terminal arrows.
READABLE |= {"SSet.stdSimplex.isTerminalObj₀", "SSet.isInitialOfNotNonempty", "SSet.isTerminalHoFunctorDeltaZero"}
# JB729: A vertex viewed as an arrow from the tensor unit, The unit and terminal comparisons.
READABLE |= {"SSet.hoFunctor.unitHomEquiv", "SSet.hoFunctor.terminalIso"}
# JB728: The realization of the simplicial interval, The two endpoint maps.
READABLE |= {"SSet.stdSimplex.toSSetObjI", "SSet.stdSimplex.toTopObjIsoI"}
# JB727: Singular simplices of a totally disconnected space, The constant simplicial set comparison.
READABLE |= {"TopCat.toSSetIsoConst"}
# JB726: Ranks on the data of a simplicial pairing, Two descriptions of a rank function.
READABLE |= {"SSet.Subcomplex.PairingCore.rankFunctionEquiv"}
# JB725: Transporting a simplicial pairing, Preservation of regularity.
READABLE |= {"SSet.Subcomplex.Pairing.ofIso", "SSet.Subcomplex.Pairing.op"}
# JB724: Natural ranks of a simplicial pairing, Strong and weak rank functions.
READABLE |= {"SSet.Subcomplex.Pairing.rank", "SSet.Subcomplex.Pairing.rank'", "SSet.Subcomplex.Pairing.rankFunction", "SSet.Subcomplex.Pairing.RankFunction.toWeakRankFunction"}
# JB723: A regular pairing on the relative simplices, Inner face indices.
READABLE |= {"SSet.Subcomplex.Pairing.IsInner", "SSet.strongAnodyneExtensions"}
# JB722: Forgetting the inner anodyne condition, Lifting against inner fibrations.
READABLE |= {"SSet.innerFibrations", "SSet.InnerFibration", "SSet.innerAnodyneExtensions", "SSet.anodyneExtensions"}
# JB721: Factoring a coface through the boundary, Generating boundary and horn inclusions.
READABLE |= {"SSet.boundary.ι", "SSet.boundary.faceι", "SSet.modelCategoryQuillen.I", "SSet.modelCategoryQuillen.J"}
# JB720: A uniquely occurring face, Finding the face index.
READABLE |= {"SSet.S.IsUniquelyCodimOneFace"}
# JB719: The semisimplex functor of a nonsingular simplicial set, A standard simplex chart.
READABLE |= {"SSet.N.toSemiSimplexCategory", "SemiSimplexCategory.homOfMono", "SSet.Nonsingular.iso"}
# JB718: Transport outside a subcomplex, Reversal outside a subcomplex.
READABLE |= {"SSet.Subcomplex.N.orderIsoOfIso", "SSet.Subcomplex.N.opEquiv", "SSet.N.opEquiv"}
# JB717: Reindexing a nondegenerate simplex, Membership after transport.
READABLE |= {"SSet.Subcomplex.N.mk", "SSet.Subcomplex.N.cast"}
# JB716: A nondegenerate simplex in a finite simplicial set, Finiteness in each degree.
READABLE |= {"SSet.HasDimensionLT", "SSet.HasDimensionLE", "SSet.Finite"}
# JB715: The subdivision of a standard simplex, Naturality in standard simplices.
READABLE |= {"SSet.stdSimplex.sdIso", "SimplexCategory.sd"}
# JB714: Transposing a subdivision map, The inverse transpose.
READABLE |= {"SSet.sd", "SSet.ex", "SSet.sdExAdjunction"}
# JB713: The unit of simplicial reversal, The opposite simplicial map.
READABLE |= {"SSet.opFunctor", "SSet.opEquivalence", "SSet.opFunctorCompOpFunctorIso"}
# JB712: The degree of a simplex under a simplicial map, Two descriptions of a simplex.
READABLE |= {"SSet.S.map", "SSet.S.equivElements", "SSet.S.opEquiv"}
# JB711: The generated topology counit, The localization arrows.
READABLE |= {"TopCat.morphismPropertyWithGeneratedByTopologyEquiv"}
# JB710: The endpoints of a continuous homotopy, The singular simplicial homotopy.
READABLE |= {"TopCat.Homotopy.toSSet"}
# JB709: The least neighborhood of the empty compact set, Arrows from the initial neighborhood.
READABLE |= {"TopologicalSpace.Compacts.isInitialBotOpensOpenNhdsBot"}
# JB708: The kernel of a hull, The hull kernel correspondence.
READABLE |= {"PrimitiveSpectrum.gi"}
# JB707: Paths and singular edges, The zeroth homotopy set.
READABLE |= {"TopCat.toSSetObjEdgeEquiv", "TopCat.zerothHomotopyEquiv"}
# JB706: The embedding in a densely ordered extension, Comparison in the filled order.
READABLE |= {"Order.Fill.some"}
# JB705: The germ of an image section, Local surjections on stalks.
READABLE |= {"TopCat.Presheaf.IsLocallySurjective"}
# JB704: Successive restrictions in a flasque presheaf, Extension of sections of a flasque presheaf.
READABLE |= {"TopCat.Presheaf.IsFlasque"}
# JB703: Restriction to a finite summand, Comparing two families of sections.
READABLE |= {"CompHausLike.sigmaComparison"}
# JB702: Descent along a compact Hausdorff surjection, Uniqueness after descent.
READABLE |= {"CompHausLike.effectiveEpiStruct", "compHausLikeToCompHaus"}
# JB701: The Cauchy and uniform completions of the rationals, The inverse comparison of real completions.
READABLE |= {"rationalCauSeqPkg", "CompareReals.bourbakiPkg"}
# JB700: The underlying metric on a line bundle, Self-pairing and the zero vector.
READABLE |= {"Bundle.ContinuousRiemannianMetric.toRiemannianMetric"}
# JB699: A chart for a discrete additive action, The image of the additive chart.
READABLE |= {"Topology.IsQuotientMap.trivializationOfVAddDisjoint"}
# JB698: A chart for a discrete multiplicative action, The image of the multiplicative chart.
READABLE |= {"Topology.IsQuotientMap.trivializationOfSMulDisjoint"}
# JB697: A supremum of a countable chain, Leastness and uniqueness.
READABLE |= {"Scott.IsωSup"}
# JB696: A sequence of finite ball covers, Relative compactness of the intersection.
READABLE |= {"interUnionBalls"}
# JB695: Ideals of continuous functions and opens, The Galois insertion for function ideals.
READABLE |= {"ContinuousMap.idealOpensGI"}
# JB694: Reconstructing an open from compact opens, The order of compact open ideals.
READABLE |= {"PrespectralSpace.opensEquiv"}
# JB693: The closed set corresponding to a point, Recovering an irreducible closed set.
READABLE |= {"irreducibleSetEquivPoints", "TopologicalSpace.IrreducibleCloseds.Simps.coe"}
# JB692: The contravariant frame functor, Finite meets under inverse image.
READABLE |= {"topCatOpToFrm"}
# JB691: From points of a space to points of its locale, Basic opens of the space of locale points.
READABLE |= {"Locale.localePointOfSpacePoint", "Locale.openOfElementHom", "Locale.counitAppCont"}
# JB690: Reconstruction of an Alexandrov space, The Alexandrov unit is an isomorphism.
READABLE |= {"alexDiscEquivPreord"}
# JB689: Morphism properties of open embeddings, Images of successive open embeddings.
READABLE |= {"TopCat.isOpenEmbedding"}
# JB688: Two presheaves of continuous maps, Restriction by precomposition.
READABLE |= {"ContinuousMap.yonedaPresheaf", "ContinuousMap.yonedaPresheaf'"}
# JB687: Two views of a finite topological endomorphism, Evaluation under the forgetful functors.
READABLE |= {"FinTopCat.of"}
# JB686: Composing two uniform space morphisms, Continuity of the return map and composite.
READABLE |= {"UniformSpaceCat.Hom.hom"}
# JB685: A morphism from a closed profinite subgroup, Preservation of the subgroup operations.
READABLE |= {"ProfiniteGrp.ofClosedSubgroup", "ProfiniteGrp.Hom.hom"}
# JB684: The Stonean cover of a compact Hausdorff space, The associated profinite cover.
READABLE |= {"Stonean.stoneanToCompHausEffectivePresentation", "Profinite.profiniteToCompHausEffectivePresentation"}
# JB683: Two projective presentations by ultrafilters, Principal ultrafilters in the profinite presentation.
READABLE |= {"CompHaus.projectivePresentation", "Profinite.projectivePresentation"}
# JB682: The product of two compact Hausdorff spaces, The disjoint union of two compact Hausdorff spaces.
READABLE |= {"CompHausLike.productCone", "CompHausLike.productIsLimit", "CompHausLike.coproductCocone", "CompHausLike.coproductIsColimit"}
# JB681: The lift of a topological space, Forgetting topology and lifting.
READABLE |= {"TopCat.uliftFunctorObjHomeo", "TopCat.uliftFunctorCompForgetIso"}
# JB680: A trivialization from disjoint sheets, The product chart for discrete sheets.
READABLE |= {"IsOpen.trivializationDiscrete"}
# JB679: Using the actual fiber at a covered point, Using the given model fiber.
READABLE |= {"IsEvenlyCovered.toTrivialization", "IsEvenlyCovered.toTrivialization'"}
# JB678: The inverse bundle chart, The forward bundle chart.
READABLE |= {"Bundle.Pretrivialization.setSymm", "Bundle.Trivialization.Simps.apply", "Bundle.Trivialization.Simps.symm_apply"}
# JB677: Selecting a partial refinement, The supremum of partial refinements.
READABLE |= {"ShrinkingLemma.PartialRefinement.chainSup", "ShrinkingLemma.PartialRefinement.find", "ShrinkingLemma.PartialRefinement.chainSupCarrier"}
# JB676: Disjoint unions of fibers, Fibers inside a fiber.
READABLE |= {"TopologicalSpace.Fiber.sigmaIsoHom", "TopologicalSpace.Fiber.sigmaIncl", "TopologicalSpace.Fiber.sigmaInclIncl"}
# JB675: Extension of a valuation to the completion, The value group after completion.
READABLE |= {"Valued.extension", "Valued.valueGroup₀_hom_extensionValuation", "Valued.valueGroup₀_equiv_extensionValuation"}
# JB674: The coinduced localization topology, Pullbacks from a localization.
READABLE |= {"Localization.ringTopology"}
# JB673: The left unit homotopy, The right unit homotopy.
READABLE |= {"HSpace.eHmul", "HSpace.hmulE"}
# JB672: The open path component of zero, Subtraction inside the component.
READABLE |= {"OpenNormalAddSubgroup.pathComponentZero"}
# JB671: The affine chart in the projective line, The inverse projective chart.
READABLE |= {"OnePoint.equivProjectivization"}
# JB670: Spaces generated by a family of tests, Continuity in both directions.
READABLE |= {"Topology.IsGeneratedBy.homeomorph"}
# JB669: Choosing a generated topology, All the opens of a generating family.
READABLE |= {"TopologicalSpace.gciGenerateFrom", "WithTopology.equiv"}
# JB668: The upper set of a clopen upper set, Clopenness of the upper carrier.
READABLE |= {"ClopenUpperSet.toUpperSet", "ClopenUpperSet.Simps.coe"}
# JB667: Pulling back an open neighborhood, Lattice operations on neighborhoods.
READABLE |= {"TopologicalSpace.OpenNhdsOf.comap"}
# JB666: The frame of open sets, The interior coinsertion.
READABLE |= {"TopologicalSpace.Opens.frameHom", "TopologicalSpace.Opens.gi"}
# JB665: A module basis from compatible filter bases, Multiplication near zero.
READABLE |= {"ModuleFilterBasis.ofBases"}
# JB664: Powers as open additive subgroups, Subtraction inside an adic neighborhood.
READABLE |= {"Ideal.openAddSubgroup"}
# JB663: Nonnegative units are positive, Inverting the homeomorphism.
READABLE |= {"Nonneg.unitsHomeomorphPos"}
# JB662: The multiplicative equivalence of a singleton, The additive equivalence of a singleton.
READABLE |= {"ContinuousMulEquiv.ofUnique", "ContinuousAddEquiv.ofUnique"}
# JB661: Evaluation under continuous perfect duality, The inverse pairing isomorphism.
READABLE |= {"LinearMap.toContPerfPair"}
# JB660: Uniform convergence on bounded sets, Equality of multilinear forms.
READABLE |= {"ContinuousMultilinearMap.toUniformOnFun"}
# JB659: Coinducing a group topology, Coinducing an additive group topology.
READABLE |= {"GroupTopology.coinduced", "AddGroupTopology.coinduced"}
# JB658: A neighborhood basis at the identity, The additive neighborhood function.
READABLE |= {"GroupFilterBasis.N", "AddGroupFilterBasis.N"}
# JB657: Reconstructing a metric uniformity, Building from the entourage filter.
READABLE |= {"UniformSpace.toCore", "UniformSpace.Core.mk'", "UniformSpace.Core.mkOfBasis"}
# JB656: A copy with the cofinite topology, Complements of finite sets.
READABLE |= {"CofiniteTopology.of", "WithTopology.equiv"}
# JB655: The domain copy for multiplicative actions, The domain copy for additive actions.
READABLE |= {"DomMulAct.mkHomeomorph", "DomAddAct.mkHomeomorph"}
# JB654: A weight supported on one point, Pushforward of a local weight.
READABLE |= {"Function.locallyFinsuppWithin.single", "Function.locallyFinsupp.map"}
# JB653: Restriction of an affine automorphism, The inverse on the image subspace.
READABLE |= {"AffineSubspace.subtypeA", "ContinuousAffineEquiv.affineSubspaceMap"}
# JB652: A compactly supported bounded function, The ideal of compactly supported functions.
READABLE |= {"compactlySupported", "ContinuousMap.toUniformOnFunIsCompact"}
# JB651: A local formula for gluing, Continuity and restriction.
READABLE |= {"ContinuousMap.liftCover'"}
# JB650: Lifting a homotopy relative to a set, The final lift and a stationary track.
READABLE |= {"IsCoveringMap.liftHomotopyRel"}
# JB649: A straight line homotopy, A second homotopy subject to a slice condition.
READABLE |= {"ContinuousMap.Homotopy.affine", "ContinuousMap.Homotopy.Simps.apply", "ContinuousMap.HomotopyWith.Simps.apply"}
# JB648: Assembling units of a restricted product, The canonical equivalence on units.
READABLE |= {"RestrictedProduct.unitsEquiv", "RestrictedProduct.coeUnits", "RestrictedProduct.mkUnit"}
# JB647: Restriction at every coordinate, No coordinate restrictions.
READABLE |= {"RestrictedProduct.homeoTop", "RestrictedProduct.homeoBot"}
# JB646: A function constant on path components, Connected and path components.
READABLE |= {"ZerothHomotopy.lift", "ZerothHomotopy.toConnectedComponents", "connectedComponentsEquivZerothHomotopy"}
# JB645: Adjoining a greatest element, Adjoining a least element.
READABLE |= {"WithTop.sumHomeomorph", "WithBot.sumHomeomorph"}
# JB644: Coding the Hilbert cube, Continuity and surjectivity of the coding.
READABLE |= {"Real.fromBinary", "cantorToHilbert"}
# JB643: An optimal coupling of adjacent spaces, Gluing along a finite initial segment.
READABLE |= {"GromovHausdorff.optimalGHInjl", "GromovHausdorff.optimalGHInjr", "GromovHausdorff.auxGluing"}
# JB642: Coordinates from reference distances, A compact space in the bounded sequences.
READABLE |= {"KuratowskiEmbedding.embeddingOfSubset", "kuratowskiEmbedding", "NonemptyCompacts.kuratowskiEmbedding"}
# JB641: A separating sequence of coordinates, Passing to the induced metric.
READABLE |= {"Metric.PiNatEmbed.embed", "Metric.PiNatEmbed.toPiNatEquiv", "Metric.PiNatEmbed.toPiNatHomeo"}
# JB640: The first logarithmic radius, Removal of the smaller ball.
READABLE |= {"PairReduction.logSizeBallSeq", "PairReduction.logSizeBallStruct.smallBall", "PairReduction.logSizeBallStruct.ball"}
# JB639: Two presentations of a multiplicative subgroup, Two presentations of an additive subgroup.
READABLE |= {"Subgroup.subgroupOfContinuousMulEquivOfLe", "AddSubgroup.addSubgroupOfContinuousAddEquivOfLe"}
# JB638: The first isomorphism theorem for a strict homomorphism, The additive first isomorphism theorem.
READABLE |= {"ContinuousMulEquiv.quotientKerEquivRange", "ContinuousAddEquiv.quotientKerEquivRange"}
# JB637: Units of a product of real lines, Additive units of the product.
READABLE |= {"ContinuousMulEquiv.piUnits", "ContinuousAddEquiv.piAddUnits"}
# JB636: Pulling back a circle character, Continuity in the endomorphism.
READABLE |= {"PontryaginDual.map", "PontryaginDual.mapHom"}
# JB635: Transport between quotient spaces, Changing a presentation.
READABLE |= {"Homeomorph.Quot.congr", "Homeomorph.Quot.congrLeft", "Homeomorph.Quot.congrRight"}
# JB634: A continuous algebra endomorphism, Transporting units.
READABLE |= {"ContinuousAlgHom.Simps.coe", "ContinuousAlgHom.Simps.apply", "Units.mapContinuousMulEquiv", "ContinuousMulEquiv.Simps.symm_apply"}
# JB633: Transporting an endomorphism, Conjugation on the algebra of operators.
READABLE |= {"ContinuousLinearEquiv.conjContinuousAlgEquiv", "ContinuousLinearEquiv.toContinuousAddEquiv", "ContinuousAddEquiv.Simps.symm_apply"}
# JB632: Evaluation in two presentations of a weak topology, Passing to the weak topology from the full dual.
READABLE |= {"WeakBilin.eval", "LinearMap.IsWeak.eval", "WeakSpace.map", "toWeakSpaceCLM"}
# JB631: Extension from a normed field, Completing a bicontinuous automorphism.
READABLE |= {"UniformSpace.Completion.mapRingHom", "UniformSpace.Completion.mapRingEquiv", "UniformSpace.Completion.hatInv", "UniformSpace.Completion.extensionHom"}
# JB630: A functional extended to the completion, Completing both domain and target.
READABLE |= {"UniformSpace.Completion.toCompl", "UniformSpace.Completion.toComplL", "ContinuousLinearMap.fromCompletion", "AddMonoidHom.extension", "AddMonoidHom.completion"}
# JB629: Composing continuous open maps, The identity and an equal representative.
READABLE |= {"ContinuousOpenMap.comp", "ContinuousOpenMap.id", "ContinuousOpenMap.copy"}
# JB628: Functional calculus in the unitization, Spectrum and range in the unitization.
READABLE |= {"cfcₙAux"}
# JB627: A star endomorphism as a completely positive map, Positivity at matrix level.
READABLE |= {"CompletelyPositiveMapClass.toCompletelyPositiveLinearMap"}
# JB626: Two commuting bounded operators, The commutant as an algebra.
READABLE |= {"VonNeumannAlgebra.commutant"}
# JB625: A character as a continuous functional, Strong and compact convergence.
READABLE |= {"AlgHom.toContinuousLinearMap", "ContinuousLinearEquiv.toCompactConvergenceCLM"}
# JB624: Restriction of a locally finite weight, Combining weights on a ball.
READABLE |= {"Function.locallyFinsuppWithin.toClosedBall"}
# JB623: Passing to a measurable copy, Measurable subsets in the two presentations.
READABLE |= {"MeasurableEquiv.toLp"}
# JB622: The pairing with a function of temperate growth, Linearity of a regular tempered distribution.
READABLE |= {"Function.HasTemperateGrowth.toTemperedDistribution"}
# JB621: Recovering an absolutely convex neighborhood, The filter from a single gauge.
READABLE |= {"gaugeSeminormFamily", "SeminormFamily.moduleFilterBasis"}
# JB620: Lengths of spectral tuples, Reconstruction from a spectral tuple.
READABLE |= {"LinearMap.IsSymmetric.diagonalization"}
# JB619: Adding one variable to a multilinear form, Tensor evaluation of a multilinear form.
READABLE |= {"ContinuousLinearMap.continuousMultilinearMapOption", "PiTensorProduct.toDualContinuousMultilinearMap"}
# JB618: A Taylor polynomial at its center, The exponential Cauchy sequence.
READABLE |= {"taylorWithin", "Complex.exp'"}
# JB617: A finite character expansion, Convolution and character sums.
READABLE |= {"BoundedContinuousFunction.charAlgHom"}
# JB616: Writing a vector group multiplicatively, Inversion and the triangle inequality.
READABLE |= {"normGroupNorm", "normAddGroupNorm"}
# JB615: Boundary coefficients of a polynomial, Restriction to the unit circle.
READABLE |= {"Polynomial.toAddCircle"}
# JB614: A geometric series of binary digits, Ordering the sums and recovering the digits.
READABLE |= {"Cardinal.cantorFunction"}
# JB613: Cokernel descent for seminormed groups, Norm nonincreasing endomorphisms.
READABLE |= {"SemiNormedGrp.Hom.Simps.hom", "SemiNormedGrp.isColimitCokernelCocone", "SemiNormedGrp₁.Hom.Simps.hom", "SemiNormedGrp₁.Hom.hom"}
# JB612: Real coordinates of a quaternion, The affine coordinate equivalence.
READABLE |= {"Quaternion.linearIsometryEquivTuple", "IsometryEquiv.toRealAffineIsometryEquiv"}
# JB611: A functional and a direction, The set exposed by a functional.
READABLE |= {"ContinuousLinearEquiv.coord", "ContinuousLinearMap.smulRightL", "ContinuousLinearMap.toExposed"}
# JB610: Two base profiles on the real line, Normalizing a smooth bump.
READABLE |= {"someContDiffBumpBase", "ContDiffBumpBase.ofInnerProductSpace", "ContDiffBump.normed"}
# JB609: An internal orthogonal direct sum, Synthesis of a square summable tuple.
READABLE |= {"DirectSum.IsInternal.isometryL2OfOrthogonalFamily", "OrthogonalFamily.linearIsometry"}
# JB608: The invariant norm in a finite normal extension, Multiplicativity of the spectral norm.
READABLE |= {"spectralAlgNorm", "spectralAlgNorm_of_finiteDimensional_normal", "spectralMulAlgNorm", "IsUltrametricDist.algNormOfAlgEquiv", "IsUltrametricDist.invariantExtension", "algNormFromConst"}
# JB607: Two readings of the trace, Positivity in coordinates.
READABLE |= {"LinearMap.tracePositiveLinearMap", "Matrix.tracePositiveLinearMap"}
# JB606: The dual of a weak pairing, Interchanging the two arguments.
READABLE |= {"LinearMap.leftDualEquiv", "LinearMap.rightDualEquiv"}
# JB605: Inverting the essential part of a Fredholm operator, The summands of a Fredholm splitting.
READABLE |= {"ContinuousLinearMap.FredholmPackage.quasiInverse", "ContinuousLinearMap.IsFredholm.fredholmPackage"}
# JB604: Adjusting an orthonormal basis, Choosing an oriented frame.
READABLE |= {"Orientation.finOrthonormalBasis", "OrthonormalBasis.adjustToOrientation"}
# JB603: A controlled inverse of an automorphism, A choice of preimages for a surjection.
READABLE |= {"ContinuousLinearEquiv.toNonlinearRightInverse", "ContinuousLinearMap.nonlinearRightInverseOfSurjective"}
# JB602: The Euclidean norm of an orthogonal splitting, Inverting the splitting.
READABLE |= {"Submodule.orthogonalDecomposition"}
# JB601: A quarter turn on closed real subspaces, Orthogonal and symplectic complements.
READABLE |= {"ClosedSubmodule.orthogonal", "ClosedSubmodule.mulI"}
# JB600: Extending real functionals on the complex line, Inversion and complex conjugation.
READABLE |= {"StrongDual.extendRCLikeL", "StrongDual.extendRCLikeₗᵢ", "Complex.conjCAE"}
# JB599: Taking the closure of a cone containing zero, Closure as a convex cone.
READABLE |= {"PointedCone.closure", "ConvexCone.closure"}
# JB598: Riesz functionals and evaluation, Weak and strong evaluation.
READABLE |= {"InnerProductSpace.toDualMap", "NormedSpace.inclusionInDoubleDual", "NormedSpace.inclusionInDoubleDualWeak"}
# JB597: Additive structure of a ring norm, Two views of a multiplicative norm.
READABLE |= {"RingNorm.toAddGroupNorm", "MulRingNorm.toAddGroupNorm", "MulRingSeminorm.toMonoidWithZeroHom"}
# JB596: A geometric realization on given vertices, Removal of the empty face.
READABLE |= {"Geometry.SimplicialComplex.ofAffineIndependent", "Geometry.SimplicialComplex.ofErase", "Geometry.SimplicialComplex.ofSubcomplex"}
# JB595: Evaluation and linear postcomposition, Derivatives of a point mass.
READABLE |= {"Distribution.lineDerivCLM", "Distribution.delta", "Distribution.mapCLM"}
# JB594: Extending a trial curve, One Picard step.
READABLE |= {"ODE.FunSpace.next", "ODE.FunSpace.compProj", "ODE.FunSpace.toContinuousMap"}
# JB593: The abstract complex of a graph, Realization in a free real vector space.
READABLE |= {"Geometry.AbstractSimplicialComplex.ofSimpleGraph", "Geometry.SimplicialComplex.onFinsupp", "Geometry.SimplicialComplex.ofSimpleGraph", "Geometry.SimplicialComplex.facets"}
# JB592: Reconstruction of a Schauder basis, Recovery of the prescribed projections.
READABLE |= {"GeneralSchauderBasis.proj", "SchauderBasis.RankOneDecomposition.basis", "SchauderBasis.RankOneDecomposition.basisCoeff"}
# JB591: Exponential growth of extrema, Linear growth of extrema.
READABLE |= {"ExpGrowth.expGrowthInfTopHom", "ExpGrowth.expGrowthSupBotHom", "LinearGrowth.linearGrowthInfTopHom", "LinearGrowth.linearGrowthSupBotHom"}
# JB590: Bounded additive functionals on a completion, Linear isometries on completions.
READABLE |= {"NormedAddGroupHom.extension", "normedAddGroupHomCompletionHom", "NormedAddCommGroup.toCompl", "LinearIsometry.completion", "LinearIsometry.fromCompletion", "UniformSpace.Completion.toComplₗᵢ"}
# JB589: Coordinates in a real unitization, The sum norm on a unitization.
READABLE |= {"Unitization.splitMul", "Unitization.uniformEquivProd", "WithLp.uniformEquiv_unitization_addEquiv_prod", "WithLp.unitization_addEquiv_prod", "WithLp.unitizationAlgEquiv"}
# JB588: Angles and the complex unit circle, The multiplicative law for angles.
READABLE |= {"AddCircle.homeomorphCircle", "AddCircle.homeomorphCircle'", "AddCircle.toCircle_addChar"}
# JB587: The quadratic form of a tensor object, Tensor products of isometries.
READABLE |= {"QuadraticModuleCat.instMonoidalCategory.tensorObj", "QuadraticModuleCat.instMonoidalCategory.tensorHom"}
# JB586: Cancellation in the alternating product, Opposite and fixed contributions.
READABLE |= {"AlternatingMap.domCoprod.summand"}
# JB585: Reversing paths in the positive entry graph, Transposition and irreducibility.
READABLE |= {"Matrix.transposePath"}
# JB584: Normalizing the coefficients of a quadratic form, Preservation of bilinear and quadratic values.
READABLE |= {"LinearMap.BilinForm.Isometry.Simps.apply", "QuadraticMap.Isometry.Simps.apply", "QuadraticForm.isometryEquivSignWeightedSumSquares"}
# JB583: The projective special linear action, The standard Iwasawa structure.
READABLE |= {"Projectivization.PSLAction.toPermHom", "PSL.iwasawaT", "PSL2.Iwasawa"}
# JB582: Balancing in the tensor product, Generating relations for additivity.
READABLE |= {"TensorProduct.Eqv"}
# JB581: Assignments of vectors to a basis, Recovery of the assigned coordinates.
READABLE |= {"Module.Free.constr", "LinearEquiv.piOptionEquivProd"}
# JB580: Matrices of dual numbers, Actions of the coefficient matrices.
READABLE |= {"Matrix.dualNumberEquiv", "Matrix.toLpLin", "Matrix.toLpLinAlgEquiv"}
# JB579: Smith bases of nonzero ideals, Restriction to the integral submodule.
READABLE |= {"Ideal.smithNormalForm", "Submodule.smithNormalFormOfRankEq"}
# JB578: The linear action of unitary matrices, The opposite ring and convolution.
READABLE |= {"Matrix.UnitaryGroup.toGL", "Matrix.UnitaryGroup.embeddingGL", "Matrix.conjTransposeRingEquiv", "WithConv.matrixToLin'StarAlgEquiv"}
# JB577: The pin and spin groups as groups of units, The graded and even Clifford algebras.
READABLE |= {"pinGroup.toUnits", "spinGroup.toUnits", "CliffordAlgebra.GradedAlgebra.ι", "CliffordAlgebra.even.lift.aux"}
# JB576: Commuting tensor generators, The multivariate polynomial presentation.
READABLE |= {"IsSymmetricAlgebra.equiv", "TensorAlgebra.SymRel", "SymmetricAlgebra.equivMvPolynomial"}
# JB575: Conjugation by a linear equivalence, Postcomposition of a bilinear map.
READABLE |= {"LinearMap.GeneralLinearGroup.congrLinearEquiv", "LinearEquiv.congrRight₂"}
# JB574: Quotient equivalences chosen by dimension, Order reversal by dual annihilators.
READABLE |= {"FiniteDimensional.LinearEquiv.quotEquivOfEquiv", "FiniteDimensional.LinearEquiv.quotEquivOfQuotEquiv", "Subspace.dualAnnihilatorGci"}
# JB573: Two-sided ideals of the matrix ring, Matrix ring congruences.
READABLE |= {"RingCon.ofMatrix", "TwoSidedIdeal.equivMatrix", "TwoSidedIdeal.orderIsoMatrix"}
# JB572: A barycentric region in a simplex, Symmetry and vertices of a regular simplex.
READABLE |= {"Affine.Simplex.setInterior", "Affine.Simplex.mkOfPoint", "Affine.Simplex.Regular"}
# JB571: A projective point and a nonzero scalar, The projective orbit space.
READABLE |= {"Projectivization.Subspace.gi", "Projectivization.equivQuotientOrbitRel", "Projectivization.nonZeroEquivProjectivizationProdUnits"}
# JB570: Restricting an affine equivalence, Affine and linear span criteria.
READABLE |= {"AffineEquiv.ofEq", "AffineEquiv.affineSubspaceMap", "AffineSubspace.gciMapComap", "AffineSubspace.gi", "Submodule.gi"}
# JB569: Images of products of subspaces, The full range.
READABLE |= {"MultilinearMap.map", "MultilinearMap.range"}
# JB568: The basis of a finite tensor product, Separating a marked factor.
READABLE |= {"Basis.piTensorProduct", "PiTensorProduct.equivPiTensorComplSingletonTensor"}
# JB567: Tensor products of finitely supported functions, Direct sums and dependent supports.
READABLE |= {"PiTensorProduct.ofFinsuppEquiv", "PiTensorProduct.ofFinsuppEquiv'", "PiTensorProduct.ofDFinsuppEquiv", "PiTensorProduct.ofDirectSumEquiv"}
# JB566: Factoring a quadratic form through a quotient, Upper triangular representatives.
READABLE |= {"QuadraticMap.toBilin", "QuadraticMap.toBilinHom", "QuadraticMap.lift"}
# JB565: The quadratic form of a dual pair, Differences of quadratic forms and direct products.
READABLE |= {"QuadraticForm.dualProdIsometry", "QuadraticForm.dualProdProdIsometry", "QuadraticForm.toDualProd"}
# JB564: Duality on pure tensors, The degree zero tensor power.
READABLE |= {"TensorPower.cast", "TensorPower.algebraMap₀", "TensorPower.mulEquiv", "TensorPower.multilinearMapToDual", "TensorPower.pairingDual"}
# JB563: Transporting nonzero vectors, Passing to rays.
READABLE |= {"Module.Ray.map", "RayVector.mapLinearEquiv", "Module.Ray.someRayVector"}
# JB562: Choosing a basis for a given orientation, Reindexing the basis.
READABLE |= {"Module.Basis.adjustToOrientation", "Orientation.someBasis", "Orientation.reindex", "Module.Ray.map"}
# JB561: Tensoring a direct limit on the right, Tensoring a direct limit on the left.
READABLE |= {"TensorProduct.directLimitLeft", "TensorProduct.directLimitRight", "TensorProduct.toDirectLimit", "TensorProduct.fromDirectLimit"}
# JB560: Reducing an integral basis, The universal properties of the quotient.
READABLE |= {"ModN.mkQ", "ModN.liftEquiv", "ModN.liftEquiv'", "ModN.basis"}
# JB559: Tensor products of bilinear maps and forms, Extension of scalars.
READABLE |= {"LinearMap.BilinForm.tmul", "LinearMap.BilinMap.tmul", "LinearMap.BilinMap.baseChange", "LinearMap.BilinMap.tensorDistrib"}
# JB558: A base criterion using only roots, The resulting simple coroots.
READABLE |= {"RootPairing.Base.mk'"}
# JB557: A root pairing from a bilinear form, Coroots of reflective vectors.
READABLE |= {"RootPairing.ofBilinear"}
# JB556: Two constructions of a root pairing, The spanning conditions.
READABLE |= {"RootPairing.mk'", "RootPairing.mk''"}
# JB555: Rational spans of roots and coroots, Restriction of the scalar field.
READABLE |= {"RootPairing.restrictScalars'", "RootPairing.restrictScalars", "RootPairing.restrictScalarsRat"}
# JB554: Reconstruction of a simple Lie algebra, Preservation of Lie algebra operations.
READABLE |= {"RootPairing.GeckConstruction.equivLieAlgebra"}
# JB553: The Cartan matrix of the Geck basis, Recovery of the root system.
READABLE |= {"RootPairing.Base.cartanMatrixIn", "RootPairing.Base.equivOfCartanMatrixEq", "RootPairing.GeckConstruction.basis", "RootPairing.GeckConstruction.equivRootSystem"}
# JB552: The generators in the Geck construction, The involution interchanging opposite roots.
READABLE |= {"RootPairing.GeckConstruction.v", "RootPairing.GeckConstruction.cartanSubalgebra", "RootPairing.GeckConstruction.ω", "RootPairing.GeckConstruction.ωConj"}
# JB551: The invariant form of a real root system, Polarization as an equivalence.
READABLE |= {"RootPairing.PolarizationEquiv", "RootPairing.toInvariantForm"}
# JB550: Transport of roots and coroots, Interchanging roots and coroots.
READABLE |= {"RootPairing.flipEquiv", "RootPairing.coxeterWeight", "RootPairing.map"}
# JB549: Actions on the roots, The two natural representations.
READABLE |= {"RootPairing.weylGroup.ofIdx", "RootPairing.weylGroupToPerm", "RootPairing.weylGroupRootRep", "RootPairing.weylGroupCorootRep"}
# JB548: The canonical positive form on a root span, Copolarization and invariance.
READABLE |= {"RootPairing.CoPolarization", "RootPairing.CoPolarizationIn", "RootPairing.RootFormIn", "RootPairing.posRootForm", "RootPairing.RootPositiveForm.posForm", "RootPairing.RootPositiveForm.rootLength", "RootPairing.RootPositiveForm.toInvariantForm"}
# JB547: A sheaf of locally invariant maps, The pointwise condition.
READABLE |= {"StructureGroupoid.LocalInvariantProp.sheaf"}
# JB546: The topology generated by an atlas, Coordinates on open subsets.
READABLE |= {"ChartedSpaceCore.openPartialHomeomorph"}
# JB545: Evaluation of vector fields, Pushing vectors through a local coordinate change.
READABLE |= {"ContMDiffSection.coeAddHom", "OpenPartialHomeomorph.MDifferentiable.mfderiv"}
# JB544: Coordinate changes of a vector bundle core, Transitions of a vector prebundle.
READABLE |= {"VectorBundleCore.IsContMDiff", "VectorPrebundle.IsContMDiff"}
# JB543: The oriented tangent of a real segment, Projection and inclusion.
READABLE |= {"oneTangentSpaceIcc"}
# JB542: Torsion of the Levi-Civita connection, The defining properties of the connection.
READABLE |= {"CovariantDerivative.IsLeviCivitaConnection"}
# JB541: Conical hulls, Simplicial cones.
READABLE |= {"PointedCone.IsSimplicial"}
# JB540: Distance along a chosen normal, Changing the base point of the normal.
READABLE |= {"AffineSubspace.signedInfDist"}
# JB539: Weights for the Monge point, Displacement from a face centroid.
READABLE |= {"Affine.Simplex.mongePointWeightsWithCircumcenter", "Affine.Simplex.mongePointVSubFaceCentroidWeightsWithCircumcenter"}
# JB538: Planar rotation as a linear isometry, Changing the sense of rotation.
READABLE |= {"Orientation.rotationAux", "EuclideanGeometry.o"}
# JB537: Block contributions to a composite series, Regrouping compositions.
READABLE |= {"FormalMultilinearSeries.applyComposition", "FormalMultilinearSeries.compAlongComposition", "Composition.sigmaCompositionAux", "ContinuousMultilinearMap.compAlongComposition", "Composition.sigmaEquivSigmaPi"}
# JB536: Open subgroups of a ring, A compatible module topology.
READABLE |= {"RingFilterBasis.SubmodulesBasis", "RingFilterBasis.moduleFilterBasis", "RingSubgroupsBasis.openAddSubgroup", "SubmodulesBasis.openAddSubgroup", "SubmodulesBasis.toModuleFilterBasis"}
# JB535: Distributing a tensor of linear forms, The inverse obtained from bases.
READABLE |= {"PiTensorProduct.dualDistribInvOfBasis", "PiTensorProduct.dualDistrib", "PiTensorProduct.dualDistribEquivOfBasis", "PiTensorProduct.dualDistribEquiv"}
# JB534: Symmetric tensor evaluations, The symmetric quotient.
READABLE |= {"SymmetricPower.Rel", "SymmetricPower.tprod", "SymmetricPower.mk", "SymmetricPower.smul'"}
# JB533: Euclidean reduction of two by two matrices, Standard representatives.
READABLE |= {"FixedDetMatrices.reduce", "FixedDetMatrices.reduceStep", "FixedDetMatrices.reps", "FixedDetMatrices.reduce_rec"}
# JB532: The area form in an oriented plane, A basis obtained by rotation.
READABLE |= {"Orientation.rightAngleRotationAux₁", "Orientation.basisRightAngleRotation", "Orientation.areaForm'", "Orientation.rightAngleRotationAux₂"}
# JB531: Pairings of square-summable families, Products of square-summable families.
READABLE |= {"lp.dualPairing", "lp.holder", "lp.holderₗ", "lp.mapCLM", "lp.holderL"}
# JB530: Changing the inner radius of a smooth bump, The nonzero set of a revised bump.
READABLE |= {"SmoothBumpFunction.updateRIn"}
# JB529: Passing to a continuous bump covering, The associated smooth partition of unity.
READABLE |= {"SmoothBumpCovering.toSmoothPartitionOfUnity", "SmoothBumpCovering.ind", "SmoothBumpCovering.IsSubordinate", "SmoothBumpCovering.toBumpCovering"}
# JB528: Adding a form to a connection, Differences of connections.
READABLE |= {"ContMDiffCovariantDerivativeOn", "CovariantDerivative.ContMDiffCovariantDerivative", "CovariantDerivative.addOneForm", "CovariantDerivative.difference"}
# JB527: Passing to the underlying tangent metric, The canonical metric of an inner product space.
READABLE |= {"Bundle.ContMDiffRiemannianMetric.toRiemannianMetric", "Bundle.ContMDiffRiemannianMetric.toContinuousRiemannianMetric", "riemannianMetricVectorSpace"}
# JB526: The induced local tangent frame, Linearity of a local frame coefficient.
READABLE |= {"Bundle.Trivialization.localFrameCoeff", "Bundle.Trivialization.localFrame", "Bundle.Trivialization.basisAt"}
# JB525: Tangent coordinate changes, The tangent bundle core.
READABLE |= {"tangentCoordChange", "tangentBundleCore"}
# JB524: Smooth coordinate changes, Conditions relative to a set.
READABLE |= {"Diffeomorph.toContMDiffMap", "DifferentiableWithinAtProp", "StructureGroupoid.IsLocalStructomorphWithinAt"}
# JB523: Evaluation of invariant derivations, Evaluation and translations.
READABLE |= {"Derivation.evalAt", "ContMDiffFunction.evalAt", "PointedContMDiffMap.eval", "LeftInvariantDerivation.evalAt", "LeftInvariantDerivation.coeFnAddMonoidHom", "smoothLeftMul", "smoothRightMul"}
# JB522: The two interval coordinates, Boundary and corner models.
READABLE |= {"IccLeftChart", "IccRightChart", "modelWithCornersEuclideanHalfSpace", "modelWithCornersEuclideanQuadrant"}
# JB521: Conformal structure preserving maps, Inverse maps and the conformal groupoid.
READABLE |= {"Structomorph.refl", "Structomorph.symm", "Structomorph.trans", "conformalGroupoid", "conformalPregroupoid"}
# JB520: Reconstruction from plots, Generating diffeologies from families.
READABLE |= {"DiffeologicalSpace.toPlots", "DiffeologicalSpace.giGenerateFrom"}
# JB519: Products of signed words, Geodesic words.
READABLE |= {"Group.Generators.IsGeodesic", "Group.Generators.wordProd"}
# JB518: Integration as a Giry algebra, Joining measures and iterating integrals.
READABLE |= {"MeasCat.Integral"}
# JB517: Nonnegative simple functions, Order and density of the inclusion.
READABLE |= {"MeasureTheory.Lp.simpleFunc.coeSimpleFuncNonnegToLpNonneg"}
# JB516: The variation of the right limit, The associated Stieltjes measure.
READABLE |= {"BoundedVariationOn.stieltjesFunctionRightLim"}
# JB515: Normalizing a satellite configuration, Rescaling by the base radius.
READABLE |= {"Besicovitch.SatelliteConfig.centerAndRescale"}
# JB514: Masses of listed rectangles, Building an iterated measure.
READABLE |= {"MeasureTheory.Measure.tprod"}
# JB513: Constructing a measure on measurable sets, Partitions into measurable sets.
READABLE |= {"MeasureTheory.Measure.ofMeasurable", "Finpartition.toMeasurableSet"}
# JB512: The Borel isomorphism to Cantor space, Coding by measurable generators.
READABLE |= {"MeasurableSpace.mapNatBool", "PolishSpace.measurableEquivNatBoolOfNotCountable"}
# JB511: Normalizing the compact set function, Pointwise approximation of Haar content.
READABLE |= {"MeasureTheory.Measure.haar.clAddPrehaar", "MeasureTheory.Measure.haar.clPrehaar"}
# JB510: Ultralimits of densities, Additivity of the two means.
READABLE |= {"IsFoelner.mean", "IsAddFoelner.mean"}
# JB509: The representing measure, Uniqueness for regular measures.
READABLE |= {"RealRMK.rieszMeasure", "CompactlySupportedContinuousMap.integralPositiveLinearMap"}
# JB508: Two half open period intervals, Measurable weights in both coordinates.
READABLE |= {"AddCircle.measurableEquivIoc", "AddCircle.measurableEquivIco"}
# JB507: Integrating a conditional distribution function, Bounds for the chosen version.
READABLE |= {"ProbabilityTheory.Kernel.condKernelCDF"}
# JB506: Separation of an extra coordinate, Ordering the ordinary coordinates.
READABLE |= {"MeasurableEquiv.piMeasurableEquivTProd", "MeasurableEquiv.piOptionEquivProd"}
# JB505: Separating the infinite value, Recovery and measurability.
READABLE |= {"ENNReal.ennrealEquivSum", "WithTop.measurableEquivSum"}
# JB504: Convergence in distribution, Bounded continuous characters.
READABLE |= {"MeasureTheory.LevyProkhorov.toMeasureEquiv", "MeasureTheory.LevyProkhorov.probabilityMeasureHomeomorph", "BoundedContinuousFunction.probCharDual"}
# JB503: Mixtures with a full family, Mixtures on the support.
READABLE |= {"PMF.bindOnSupport"}
# JB502: Cells in a partition filtration, Sigma algebras generated by partitions.
READABLE |= {"ProbabilityTheory.partitionFiltration", "MeasurableSpace.giGenerateFrom"}
# JB501: Uncentered moments of linear functionals, Square integrable equivalence classes.
READABLE |= {"ProbabilityTheory.uncenteredCovarianceBilinDual", "StrongDual.toLp", "StrongDual.toLpₗ"}
# JB500: Eventual modifications, Measurability in the enlarged sigma algebra.
READABLE |= {"EventuallyMeasurable", "EventuallyMeasurableSet"}
# JB499: Passing to germs at the almost everywhere filter, Products and equality of germs.
READABLE |= {"MeasureTheory.AEEqFun.toGerm", "MeasureTheory.AEEqFun.toGermAddMonoidHom", "MeasureTheory.AEEqFun.toGermMonoidHom"}
# JB498: Real and imaginary signed measures, Lebesgue decomposition of a complex measure.
READABLE |= {"MeasureTheory.ComplexMeasure.HaveLebesgueDecomposition", "MeasureTheory.ComplexMeasure.equivSignedMeasure", "MeasureTheory.ComplexMeasure.equivSignedMeasureₗ", "MeasureTheory.ComplexMeasure.rnDeriv", "MeasureTheory.ComplexMeasure.singularPart"}
# JB497: Jordan decomposition of a difference, The Jordan correspondence.
READABLE |= {"MeasureTheory.Measure.jordanDecompositionOfToSignedMeasureSub", "MeasureTheory.JordanDecomposition.toSignedMeasure", "MeasureTheory.SignedMeasure.toJordanDecompositionEquiv"}
# JB496: Transport of a prepath object, Endpoint arrows and the gluing pullback.
READABLE |= {"HomotopicalAlgebra.PrepathObject.p", "HomotopicalAlgebra.PrepathObject.trans", "HomotopicalAlgebra.PrepathObject.map", "HomotopicalAlgebra.PrepathObject.toFullSubcategory"}
# JB495: Transport of a precylinder, Endpoint arrows and the gluing pushout.
READABLE |= {"HomotopicalAlgebra.Precylinder.i", "HomotopicalAlgebra.Precylinder.trans", "HomotopicalAlgebra.Precylinder.map", "HomotopicalAlgebra.Precylinder.toFullSubcategory"}
# JB494: Restriction of the target to a subcomplex, Equal and extremal subcomplexes.
READABLE |= {"SSet.Subcomplex.lift", "SSet.Subcomplex.isInitialBot", "SSet.Subcomplex.topIso", "SSet.Subcomplex.eqToIso"}
# JB493: Weights on simplicial components, Edges and connectedness.
READABLE |= {"SSet.π₀Functor", "SSet.toπ₀NatTrans", "SSet.coforkπ₀Functor", "SSet.IsPreconnected"}
# JB492: Currying with respect to a test family, Evaluation and composition on map spaces.
READABLE |= {"Topology.ContinuousMapGeneratedBy.curryEquiv", "Topology.ContinuousMapGeneratedBy.precomp", "Topology.ContinuousMapGeneratedBy.postcomp", "Topology.ContinuousMapGeneratedBy.ev"}
# JB491: The explicit topological fiber product, Comparison with the categorical pullback.
READABLE |= {"TopCat.pullbackIsoProdSubtype", "TopCat.pullbackFst", "TopCat.pullbackSnd", "TopCat.pullbackCone"}
# JB490: Endpoint inclusions of the cylinder, Reflection of the cylinder interval.
READABLE |= {"TopCat.ι₀", "TopCat.ι₁", "TopCat.I.homeomorph", "TopCat.I.symm"}
# JB489: Vectors from an affine basis, Two descriptions of affine coordinates.
READABLE |= {"AffineBasis.reindex", "AffineBasis.basisOf", "fintypeAffineCoords", "finsuppAffineCoords"}
# JB488: Functions on projective space, Lines and projective classes.
READABLE |= {"Projectivization.lift", "Projectivization.mk''", "Projectivization.mk'", "Projectivization.equivSubmodule"}
# JB487: The pointwise operator seminorms, Finite pointwise control.
READABLE |= {"PointwiseConvergenceCLM.inducingFn", "PointwiseConvergenceCLM.seminormFamily", "PointwiseConvergenceCLM.mkCLM", "PointwiseConvergenceCLM.seminorm"}
# JB486: Ultrametric balls at zero, Ultrametric balls at the identity.
READABLE |= {"IsUltrametricDist.ball_openSubgroup", "IsUltrametricDist.closedBall_openSubgroup", "IsUltrametricDist.ball_openAddSubgroup", "IsUltrametricDist.closedBall_openAddSubgroup"}
# JB485: Images of compact open sets, Comparing open and clopen sets.
READABLE |= {"TopologicalSpace.CompactOpens.map", "TopologicalSpace.CompactOpens.Simps.coe", "TopologicalSpace.CompactOpens.toOpens", "TopologicalSpace.CompactOpens.toClopens"}
# JB484: Concatenation of two subpaths, Finite concatenations of subpaths.
READABLE |= {"Path.Homotopy.concat", "Path.Homotopy.concatSubpath", "Path.Homotopy.subpathTransSubpath", "Path.Homotopy.subpathTransSubpathRefl"}
# JB483: Passing to the specialization preorder, Recovering the topology and order.
READABLE |= {"Specialization.map", "Specialization.rec", "homeoWithUpperSetTopologyorderIso", "orderIsoSpecializationWithUpperSetTopology"}
# JB482: Ultrafilter construction of the Stone Čech extension, Continuity and restriction of the extension.
READABLE |= {"preStoneCechUnit", "preStoneCechExtend", "stoneCechExtend", "ultrafilterBasis"}
# JB481: Composition in additive notation, Composition in multiplicative notation.
READABLE |= {"ContinuousAddMonoidHom.compLeft", "ContinuousAddMonoidHom.compRight", "ContinuousMonoidHom.compLeft", "ContinuousMonoidHom.compRight"}
# JB480: Adjoint functionals on a dense domain, Graphs and cores.
READABLE |= {"LinearPMap.adjointDomain", "LinearPMap.IsFormalAdjoint", "LinearPMap.adjointDomainMkCLM", "LinearPMap.adjointDomainMkCLMExtend", "LinearPMap.IsClosed", "LinearPMap.HasCore"}
# JB479: Coordinate sequences and projections, Reconstruction and coordinate bounds.
READABLE |= {"RCLike.reCLM", "RCLike.imCLM", "RCLike.cauSeqIm", "RCLike.cauSeqRe"}
# JB478: Subdivision in the Urysohn construction, Convergence of Urysohn approximants.
READABLE |= {"Urysohns.CU.approx", "Urysohns.CU.lim", "Urysohns.CU.left", "Urysohns.CU.right"}
# JB477: Identities on open sets, The range of structure groupoids.
READABLE |= {"Pregroupoid.groupoid", "continuousPregroupoid", "continuousGroupoid", "idRestrGroupoid", "idGroupoid"}
# JB476: Composition of tested maps, Passing to the generated topology.
READABLE |= {"Topology.ContinuousMapGeneratedBy.comp", "Topology.ContinuousGeneratedBy.continuousMap", "Topology.ContinuousMapGeneratedBy.id", "Topology.WithGeneratedByTopology.equivAsContinuousMapGeneratedBy", "Topology.WithGeneratedByTopology.equivSymmAsContinuousMapGeneratedBy"}
# JB475: Multiplication by a unit, Ordering ring topologies.
READABLE |= {"ContinuousAddEquiv.mulLeft", "ContinuousAddEquiv.mulRight", "RingTopology.coinduced", "RingTopology.toAddGroupTopology", "RingTopology.toAddGroupTopology.orderEmbedding"}
# JB474: Limits of the coordinates, Limits under conjugation and modulus.
READABLE |= {"Complex.cauSeqRe", "Complex.cauSeqIm", "Complex.cauSeqConj", "Complex.cauSeqNorm", "Complex.limAux"}
# JB473: Composition at infinity, The algebra of functions vanishing at infinity.
READABLE |= {"ZeroAtInftyContinuousMap.comp", "ZeroAtInftyContinuousMap.compAddMonoidHom", "ZeroAtInftyContinuousMap.compLinearMap", "ZeroAtInftyContinuousMap.compMulHom", "ZeroAtInftyContinuousMap.compNonUnitalAlgHom"}
# JB472: Extension to the point at infinity, The algebra of extended functions.
READABLE |= {"ZeroAtInftyContinuousMap.unitizationAddEquiv", "ZeroAtInftyContinuousMap.unitizationLinearEquiv", "ZeroAtInftyContinuousMap.unitizationRingEquiv", "ZeroAtInftyContinuousMap.unitizationAlgEquiv", "ZeroAtInftyContinuousMap.unitizationStarAlgEquiv"}
# JB471: Changing the absolute value, Underlying equivalences of rings and modules.
READABLE |= {"WithAbs.equiv", "WithAbs.map", "WithAbs.congr", "WithAbs.linearEquiv", "WithAbs.algEquiv"}
# JB470: The affine extension from a simplex, Composition of affine maps.
READABLE |= {"Convexity.ConvexSpace.AffineMap.comp", "Convexity.ConvexSpace.AffineMap.id", "Convexity.ConvexSpace.AffineMap.const", "Convexity.StdSimplex.affineMap", "Convexity.StdSimplex.affineMapMk"}
# JB469: Conical combinations and the zero vector, Subspace order and conical preimages.
READABLE |= {"PointedCone.comap", "ConvexCone.toPointedCone", "PointedCone.ofConeComb", "PointedCone.ofSubmoduleEmbedding", "PointedCone.ofSubmoduleLatticeHom"}
# JB468: Inner multipliers, Pairs of multiplier operators.
READABLE |= {"DoubleCentralizer.coe", "DoubleCentralizer.coeHom", "DoubleCentralizer.toProdHom", "DoubleCentralizer.toProdMulOpposite", "DoubleCentralizer.toProdMulOppositeHom"}
# JB467: Algebraic coordinates of a pair, Continuous module coordinates.
READABLE |= {"WithCStarModule.equiv", "WithCStarModule.addEquiv", "WithCStarModule.linearEquiv", "WithCStarModule.uniformEquiv", "WithCStarModule.equivL"}
# JB466: Left multiplication before GNS completion, The GNS representation.
READABLE |= {"PositiveLinearMap.ofPreGNS", "PositiveLinearMap.toPreGNS", "PositiveLinearMap.leftMulMapPreGNS", "PositiveLinearMap.gnsNonUnitalStarAlgHom", "PositiveLinearMap.gnsStarAlgHom"}
# JB465: Composition of positive continuous operators, Reconstructing positive operators.
READABLE |= {"PositiveContinuousLinearMap.toContinuousLinearMap", "PositiveContinuousLinearMap.comp", "PositiveContinuousLinearMap.id", "PositiveContinuousLinearMap.mk₀", "PositiveContinuousLinearMap.ofClass"}
# JB464: Closed images and preimages of linear subspaces, Transport by a linear homeomorphism.
READABLE |= {"Submodule.closure", "ClosedSubmodule.map", "ClosedSubmodule.comap", "ClosedSubmodule.toCloseds", "ClosedSubmodule.mapEquiv"}
# JB463: Composition of cocompact maps, Continuous monotone maps.
READABLE |= {"CocompactMap.comp", "CocompactMap.id", "CocompactMap.copy", "CocompactMapClass.toCocompactMap", "Homeomorph.toCocompactMap", "ContinuousOrderHom.comp", "ContinuousOrderHom.id", "ContinuousOrderHom.copy", "ContinuousOrderHom.toContinuousMap", "ContinuousOrderHomClass.toContinuousOrderHom"}
# JB462: Stieltjes lengths and measures, Right continuity and addition.
READABLE |= {"StieltjesFunction.length", "StieltjesFunction.id", "Monotone.stieltjesFunction", "StieltjesFunction.const", "StieltjesFunction.add"}
# JB461: Natural filtrations of processes and events, Coordinate filtrations on sequences.
READABLE |= {"MeasureTheory.filtrationOfSet", "MeasureTheory.Filtration.natural", "MeasureTheory.Filtration.piLE", "MeasureTheory.Filtration.piFinset", "MeasureTheory.Filtration.cylinderEventsCompl"}
# JB460: Compatibility of homotopies of pairs, Composition and reversal of pair homotopies.
READABLE |= {"TopPair.ofHom", "TopPair.Homotopy.refl", "TopPair.Homotopy.symm", "TopPair.Homotopy.trans", "TopPair.Homotopy.comp"}
# JB459: Topological morphisms and continuous maps, Cylinders and homotopy composition.
READABLE |= {"TopCat.Homotopy.h", "TopCat.Homotopy.refl", "TopCat.Homotopy.symm", "TopCat.Homotopy.trans", "TopCat.Homotopy.comp", "TopCat.Hom.equivContinuousMap", "TopCat.Hom.Simps.hom", "TopCat.isoOfHomeo", "TopCat.homeoOfIso", "TopCat.const"}
# JB458: The Mayer Vietoris square of two opens, Points of the site of opens.
READABLE |= {"Opens.mayerVietorisSquare", "Opens.mayerVietorisSquare'", "Opens.pointGrothendieckTopology", "Opens.pointsGrothendieckTopology", "Opens.pointGrothendieckTopologyHomEquiv"}
# JB457: The over category of an open set, Module sheaves on an open subspace.
READABLE |= {"TopologicalSpace.Opens.sheafEquivOver", "TopologicalSpace.Opens.overPullbackSheafEquivOver", "TopologicalSpace.Opens.sheafRestrictSheafEquivOver", "TopologicalSpace.Opens.sheafOfModulesEquivOver", "TopologicalSpace.Opens.sheafOfModulesEquivOverUnit", "TopologicalSpace.Opens.sheafOfModulesEquivOverInverseUnit"}
# JB456: Principal opens of an Alexandrov space, Descent along principal opens.
READABLE |= {"Alexandrov.generator", "Alexandrov.projSup", "Alexandrov.lowerCone", "Alexandrov.isLimit"}
# JB455: Compatibility and unique gluing, Gluing of functions.
READABLE |= {"TopCat.Presheaf.IsCompatible", "TopCat.Presheaf.IsGluing", "TopCat.Presheaf.IsSheafUniqueGluing", "TopCat.Presheaf.IsCompatible.sectionPairwise", "TopCat.Presheaf.objPairwiseOfFamily", "TopCat.sheafToTypes", "TopCat.presheafToType"}
# JB454: The canonical family of germs, Stalks of the sheafification.
READABLE |= {"TopCat.Presheaf.Sheafify.isGerm", "TopCat.Presheaf.Sheafify.isLocallyGerm", "TopCat.Presheaf.toSheafify", "TopCat.Presheaf.stalkToFiber", "TopCat.Presheaf.sheafifyStalkIso", "TopCat.Presheaf.EtaleSpace.homeomorph"}
# JB453: Isomorphisms from presheaf components, Inverse image of the target sheaf.
READABLE |= {"AlgebraicGeometry.PresheafedSpace.isoOfComponents", "AlgebraicGeometry.PresheafedSpace.sheafIsoOfIso", "TopCat.Sheaf.pushforwardForgetIso", "TopCat.Sheaf.pullbackIso", "TopCat.Sheaf.pullbackPushforwardAdjunction", "Topology.IsOpenEmbedding.sheafPullback", "Topology.IsOpenEmbedding.sheafPullbackIso"}
# JB452: Reconstruction from a strict Segal cone, Coskeleta and nerves.
READABLE |= {"SSet.Truncated.rightExtensionInclusion", "SSet.StrictSegal.isPointwiseRightKanExtensionAt.lift", "SSet.StrictSegal.isPointwiseRightKanExtensionAt.strArrowMk₂", "SSet.StrictSegal.isPointwiseRightKanExtensionAt", "SSet.StrictSegal.isPointwiseRightKanExtension", "CategoryTheory.Nerve.cosk₂Iso"}
# JB451: Edges of inner horns, Triangles and faces of inner horns.
READABLE |= {"SSet.horn.const", "SSet.horn.edge", "SSet.horn.edge₃", "SSet.horn.primitiveEdge", "SSet.horn.primitiveTriangle", "SSet.horn.faceι"}
# JB450: Bases of roots and coroots, Transport and integral pairings.
READABLE |= {"RootPairing.Base.toWeightBasis", "RootPairing.Base.toCoweightBasis", "RootPairing.Base.toWeightBasisInt", "RootPairing.Base.map", "RootPairing.Base.flip", "RootPairing.Base.supportMapEquiv", "RootPairing.rootSpanMem", "RootPairing.corootSpanMem", "RootPairing.root'In", "RootPairing.coroot'In", "RootPairing.coxeterWeightIn"}
# JB449: Selected balls in a metric space, Colors in the Besicovitch selection.
READABLE |= {"Besicovitch.unitBallPackage", "Besicovitch.TauPackage.iUnionUpTo", "Besicovitch.TauPackage.lastStep", "Besicovitch.TauPackage.index", "Besicovitch.TauPackage.R", "Besicovitch.TauPackage.color"}
# JB448: Partial diffeomorphisms and their composites, Invertibility of the differential.
READABLE |= {"PartialDiffeomorph.toOpenPartialHomeomorph", "PartialDiffeomorph.symm", "PartialDiffeomorph.trans", "IsLocalDiffeomorphOn", "IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv"}
# JB447: Composition of singular manifolds, Sums and products of singular manifolds.
READABLE |= {"SingularManifold.map", "SingularManifold.comap", "SingularManifold.empty", "SingularManifold.sum", "SingularManifold.toPUnit", "SingularManifold.prod"}
# JB446: Distances in a snowflake metric, The uniformity of the snowflake metric.
READABLE |= {"Metric.Snowflaking.ofSnowflaking", "Metric.Snowflaking.toSnowflaking", "Metric.Snowflaking.casesOn_toSnowflaking", "Metric.Snowflaking.homeomorph", "Metric.Snowflaking.uniformEquiv"}
# JB445: The covering sieve of a basis, Restriction to a basis and the empty open set.
READABLE |= {"TopologicalSpace.Opens.sheafRestrict", "TopCat.Presheaf.presieveOfCovering", "TopCat.Presheaf.presieveOfCovering.indexOfHom", "TopCat.Presheaf.presieveOfCovering.homOfIndex", "TopCat.Sheaf.restrictHomEquivHom", "TopCat.Sheaf.isTerminalOfEmpty", "TopCat.Sheaf.isTerminalOfEqEmpty"}
# JB444: Coequalizers of locally ringed morphisms, Pullbacks of open immersions.
READABLE |= {"AlgebraicGeometry.LocallyRingedSpace.coequalizerCoforkIsColimit", "AlgebraicGeometry.PresheafedSpace.pushforwardDiagramToColimit", "AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.pullbackConeOfLeftIsLimit", "AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.pullbackConeOfLeftIsLimit"}
# JB443: Forgetting locality, Lifting a ringed isomorphism.
READABLE |= {"AlgebraicGeometry.LocallyRingedSpace.forgetToSheafedSpace", "AlgebraicGeometry.LocallyRingedSpace.Hom.toShHom", "AlgebraicGeometry.LocallyRingedSpace.id", "AlgebraicGeometry.LocallyRingedSpace.comp", "AlgebraicGeometry.LocallyRingedSpace.homOfSheafedSpaceHomOfIsIso", "AlgebraicGeometry.LocallyRingedSpace.isoOfSheafedSpaceIso", "AlgebraicGeometry.PresheafedSpace.id", "AlgebraicGeometry.PresheafedSpace.comp", "AlgebraicGeometry.PresheafedSpace.Hom.toPshHom"}
# JB442: Global sections of sheafed spaces, Restriction along a sheafed open immersion.
READABLE |= {"AlgebraicGeometry.SheafedSpace.IsOpenImmersion", "AlgebraicGeometry.SheafedSpace.forgetToPresheafedSpace", "AlgebraicGeometry.SheafedSpace.forget", "AlgebraicGeometry.SheafedSpace.restrict", "AlgebraicGeometry.SheafedSpace.ofRestrict", "AlgebraicGeometry.SheafedSpace.Γ", "AlgebraicGeometry.SheafedSpace.sheaf", "AlgebraicGeometry.SheafedSpace.unit", "AlgebraicGeometry.SheafedSpace.restrictTopIso", "AlgebraicGeometry.SheafedSpace.IsOpenImmersion.opensFunctor", "AlgebraicGeometry.SheafedSpace.IsOpenImmersion.invApp", "AlgebraicGeometry.SheafedSpace.IsOpenImmersion.isoRestrict", "AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.toSheafedSpace", "AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.toSheafedSpaceHom"}
# JB441: Gluing locally ringed spaces, Gluing of underlying presheafed spaces.
READABLE |= {"AlgebraicGeometry.LocallyRingedSpace.GlueData.isoSheafedSpace", "AlgebraicGeometry.SheafedSpace.GlueData.isoPresheafedSpace", "AlgebraicGeometry.LocallyRingedSpace.GlueData.vPullbackConeIsLimit", "AlgebraicGeometry.SheafedSpace.GlueData.vPullbackConeIsLimit"}
# JB440: Section reconstruction under gluing, Presheafed intersections and open embeddings.
READABLE |= {"AlgebraicGeometry.PresheafedSpace.GlueData.diagramOverOpen", "AlgebraicGeometry.PresheafedSpace.GlueData.diagramOverOpenπ", "AlgebraicGeometry.PresheafedSpace.GlueData.opensImagePreimageMap", "AlgebraicGeometry.PresheafedSpace.GlueData.ιInvApp", "AlgebraicGeometry.PresheafedSpace.GlueData.ιInvAppπEqMap", "AlgebraicGeometry.PresheafedSpace.GlueData.ιInvAppπApp", "AlgebraicGeometry.PresheafedSpace.GlueData.vPullbackConeIsLimit"}
# JB439: Gluing an open cover, Gluing along open subsets.
READABLE |= {"TopCat.GlueData.ofOpenSubsets", "TopCat.GlueData.fromOpenSubsetsGlue", "TopCat.GlueData.Rel", "TopCat.GlueData.MkCore.t'", "TopCat.GlueData.mk'", "TopCat.GlueData.openCoverGlueHomeo"}
# JB438: Germs and specialization, Stalks under inverse and direct image.
READABLE |= {"TopCat.Presheaf.stalkSpecializes", "TopCat.Presheaf.stalkCongr", "TopCat.Presheaf.Γgerm", "TopCat.Presheaf.germToPullbackStalk", "TopCat.Presheaf.stalkPushforward", "TopCat.Presheaf.stalkPullbackHom", "TopCat.Presheaf.stalkPullbackInv", "TopCat.Presheaf.stalkPullbackIso"}
# JB437: Composition of edge classes, Left and right homotopies of edges.
READABLE |= {"SSet.Truncated.HomotopicL", "SSet.Truncated.HomotopicR", "SSet.Truncated.HomotopyCategory₂.homMk", "SSet.Truncated.Edge.comp", "SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac", "SSet.Truncated.Edge.compStruct"}
# JB436: Profinite limits of finite sets, Small presentations of light profinite spaces.
READABLE |= {"LightDiagram'.toLightFunctor", "lightDiagramToProfinite", "LightProfinite.toLightDiagram", "lightDiagramToLightProfinite", "lightProfiniteToLightDiagram", "LightDiagram.equivSmall", "LightProfinite.equivDiagram"}
# JB435: Tangent vectors on normed spaces, Models with corners on a normed space.
READABLE |= {"NormedSpace.fromTangentSpace", "tangentSpaceCastModel", "tangentSpaceCast", "ModelWithCorners.ofTargetUniv", "ModelWithCorners.ofConvexRange", "ModelWithCorners.pi", "contDiffPregroupoid"}
# JB434: Morphisms between manifolds, Manifold isomorphisms and diffeomorphisms.
READABLE |= {"ModelWithCorners.MfldCat.of", "ModelWithCorners.MfldCat.Hom.hom", "ModelWithCorners.MfldCat.ofHom", "ModelWithCorners.MfldCat.diffeomorphOfIso", "ModelWithCorners.MfldCat.isoOfDiffeomorph", "ModelWithCorners.MfldCat.isoEquivDiffeomorph"}
# JB433: Charts and rescaling of additive circles, Endpoint identifications and torsion.
READABLE |= {"AddCircle.equivAddCircle", "AddCircle.homeomorphAddCircle", "AddCircle.openPartialHomeomorphCoe", "AddCircle.equivIccQuot", "AddCircle.homeoIccQuot", "AddCircle.setAddOrderOfEquiv"}
# JB432: The sphere as a disk boundary, The open ball as a disk interior.
READABLE |= {"TopCat.disk", "TopCat.diskBoundary", "TopCat.sphere", "TopCat.ball", "TopCat.diskBoundaryInclusion", "TopCat.ballInclusion"}
# JB431: Composition of continuous algebra equivalences, Forgetting structure and transporting values.
READABLE |= {"ContinuousAlgEquiv.toContinuousAlgHom", "ContinuousAlgEquiv.toContinuousLinearEquiv", "ContinuousAlgEquiv.refl", "ContinuousAlgEquiv.trans", "ContinuousAlgEquiv.cast", "ContinuousAlgEquiv.toHomeomorph"}
# JB430: Functions on the open unit disc, Functions on the closed unit disc.
READABLE |= {"Complex.UnitDisc.mk", "Complex.UnitDisc.coe", "Complex.UnitDisc.casesOn", "Complex.UnitClosedDisc.mk", "Complex.UnitClosedDisc.coe", "Complex.UnitClosedDisc.casesOn"}
# JB429: Restriction of algebra norms, Multiplicative algebra norms.
READABLE |= {"MulAlgebraNorm.toAlgebraNorm", "NormedAlgebra.toMulAlgebraNorm", "AlgebraNorm.isScalarTower_restriction", "AlgebraNorm.restriction", "AlgebraNorm.toRingSeminorm'", "AlgebraNorm.toSeminorm", "MulAlgebraNorm.toSeminorm"}
# JB428: Characters of the unit torus, Fourier coefficients on a torus.
READABLE |= {"UnitAddTorus.mFourier", "UnitAddTorus.mFourierCoeff", "UnitAddTorus.mFourierLp", "UnitAddTorus.mFourierBasis", "UnitAddTorus.mFourierSubalgebra", "UnitAddTorus.measurableEquivPiIoc"}
# JB427: Linear images of convex cones, Subspaces and convex cone hulls.
READABLE |= {"ConvexCone.map", "ConvexCone.comap", "ConvexCone.Flat", "ConvexCone.IsReproducing", "ConvexCone.gi", "Submodule.toConvexCone"}
# JB426: Pullback of compactly supported functions, Positive functionals on compactly supported functions.
READABLE |= {"CompactlySupportedContinuousMap.comp", "CompactlySupportedContinuousMap.compAddMonoidHom", "CompactlySupportedContinuousMap.compMulHom", "CompactlySupportedContinuousMap.compLinearMap", "CompactlySupportedContinuousMap.compNonUnitalAlgHom", "CompactlySupportedContinuousMap.toNNRealLinear", "CompactlySupportedContinuousMap.toRealPositiveLinear"}
# JB425: The ternary expansion on the Cantor set, Binary sequences and the Cantor set.
READABLE |= {"cantorToBinary", "cantorToTernary", "cantorSequence", "cantorSetEquivNatToBool", "cantorSetHomeomorphNatToBool", "cantorSpaceHomeomorphNatToCantorSpace"}
# JB424: Composition of homotopy equivalences, Products of homotopy equivalences.
READABLE |= {"ContinuousMap.HomotopyEquiv.trans", "Homeomorph.toHomotopyEquiv", "ContinuousMap.HomotopyEquiv.refl", "ContinuousMap.HomotopyEquiv.Simps.apply", "ContinuousMap.HomotopyEquiv.Simps.symm_apply", "ContinuousMap.HomotopyEquiv.piCongrRight", "ContinuousMap.HomotopyEquiv.prodCongr"}
# JB423: The tensor product of quadratic forms, Tensor isometries.
READABLE |= {"QuadraticMap.tmul", "QuadraticForm.tmul", "QuadraticForm.tensorComm", "QuadraticForm.tensorDistrib", "QuadraticMap.tensorDistrib", "QuadraticMap.Isometry.tmul", "QuadraticMap.Isometry.ofEq", "QuadraticForm.tensorAssoc", "QuadraticForm.tensorRId", "QuadraticForm.tensorLId"}
# JB422: The universal map of a free product, Linear inclusions in the free product.
READABLE |= {"LinearAlgebra.FreeProduct.lift", "LinearAlgebra.FreeProduct.ι", "LinearAlgebra.FreeProduct.ι'", "LinearAlgebra.FreeProduct.lof", "LinearAlgebra.FreeProduct.of", "LinearAlgebra.FreeProduct.powerAlgebraEquivFreeTensorAlgebra"}
# JB421: The exterior algebra of a product, Grading and concatenation.
READABLE |= {"ExteriorAlgebra.prodEquivTensorInverse", "ExteriorAlgebra.prodEquivTensor", "ExteriorAlgebra.GradedAlgebra.liftι"}
# JB420: The determinant pairing, Antisymmetrization of pure tensors.
READABLE |= {"exteriorPower.pairingDual", "exteriorPower.alternatingMapToDual", "exteriorPower.toTensorPower"}
# JB419: The empty and singleton tensor products, Tensor products over a disjoint union.
READABLE |= {"PiTensorProduct.isEmptyEquiv", "PiTensorProduct.tmulEquiv", "PiTensorProduct.tmulEquivDep", "PiTensorProduct.mapIncl", "PiTensorProduct.subsingletonEquiv"}
# JB418: The graded tensor product, Graded multiplication and the universal lift.
READABLE |= {"GradedTensorProduct.auxEquiv", "GradedTensorProduct.of", "GradedTensorProduct.includeLeft", "GradedTensorProduct.includeRight", "GradedTensorProduct.comm", "GradedTensorProduct.lift", "GradedTensorProduct.mulHom", "GradedTensorProduct.includeLeftRingHom", "GradedTensorProduct.liftEquiv"}
# JB417: Transporting a bilinear pairing, Composition and pullback of isometries.
READABLE |= {"LinearMap.BilinForm.Isometry.comp", "LinearMap.BilinForm.Isometry.id", "LinearMap.BilinForm.Isometry.ofEq", "LinearMap.BilinForm.IsometryEquiv.toIsometry", "LinearMap.BilinForm.IsometryEquiv.refl", "LinearMap.BilinForm.IsometryEquiv.symm", "LinearMap.BilinForm.IsometryEquiv.trans", "LinearMap.BilinForm.isometryEquivOfCompLinearEquiv"}
# JB416: Generators of the tensor algebra, Tensor powers and projections.
READABLE |= {"TensorAlgebra.Rel", "TensorAlgebra.equivFreeAlgebra", "TensorPower.toTensorAlgebra", "TensorAlgebra.equivDirectSum", "FreeAlgebra.toTensor", "TensorAlgebra.algebraMapInv", "TensorAlgebra.toExterior", "TensorAlgebra.toTrivSqZeroExt", "TensorAlgebra.ιInv"}
# JB415: The linear lift of an alternating family, Projections from the exterior algebra.
READABLE |= {"ExteriorAlgebra.liftAlternating", "ExteriorAlgebra.liftAlternatingEquiv", "ExteriorAlgebra.algebraMapInv", "ExteriorAlgebra.invertibleAlgebraMapEquiv", "ExteriorAlgebra.toTrivSqZeroExt", "ExteriorAlgebra.ιInv"}
# JB414: The exterior linearization, Exterior powers by generators and relations.
READABLE |= {"exteriorPower.presentation.relations", "exteriorPower.alternatingMapLinearEquiv", "exteriorPower.oneEquiv", "exteriorPower.presentation.relationsSolutionEquiv", "exteriorPower.zeroEquiv", "exteriorPower.presentation.isPresentationCore"}
# JB413: Isometries as morphisms, The Clifford functor.
READABLE |= {"QuadraticModuleCat.Hom.toIsometry", "QuadraticModuleCat.of", "CategoryTheory.Iso.toIsometryEquiv", "QuadraticModuleCat.ofIso", "QuadraticModuleCat.cliffordAlgebra", "QuadraticModuleCat.ofHom"}
# JB412: The Clifford algebra of an orthogonal sum, Extension of scalars.
READABLE |= {"CliffordAlgebra.toProd", "CliffordAlgebra.ofProd", "CliffordAlgebra.prodEquiv", "CliffordAlgebra.equivBaseChange", "CliffordAlgebra.ofBaseChangeAux"}
# JB411: The even part of the augmented algebra, Sign change on the even part.
READABLE |= {"CliffordAlgebra.even.ι", "CliffordAlgebra.evenToNeg", "CliffordAlgebra.toEven", "CliffordAlgebra.ofEven", "CliffordAlgebra.EvenHom.compr₂", "CliffordAlgebra.even.lift", "CliffordAlgebra.evenEquivEvenNeg", "CliffordAlgebra.equivEven"}
# JB410: Changing the quadratic form, Contractions and the exterior algebra.
READABLE |= {"CliffordAlgebra.changeForm", "CliffordAlgebra.changeFormEquiv", "CliffordAlgebra.changeFormAux", "CliffordAlgebra.contractLeftAux", "CliffordAlgebra.equivExterior"}
# JB409: Products and Clifford actions, Recursive Clifford actions.
READABLE |= {"CliffordAlgebra.foldr", "CliffordAlgebra.foldl", "CliffordAlgebra.foldr'", "CliffordAlgebra.foldr'Aux"}
# JB408: Transport in a Clifford algebra, Grade involution and reversion.
READABLE |= {"CliffordAlgebra.map", "CliffordAlgebra.lift", "CliffordAlgebra.reverseOp", "CliffordAlgebra.equivOfIsometry", "CliffordAlgebra.Rel", "CliffordAlgebra.involuteEquiv", "CliffordAlgebra.reverseEquiv", "CliffordAlgebra.reverseOpEquiv", "TensorAlgebra.toClifford"}
# JB407: Transitions in the continuous alternating map bundle, Preferred charts on the continuous alternating map bundle.
READABLE |= {"Bundle.Pretrivialization.continuousAlternatingMap", "Bundle.Pretrivialization.continuousAlternatingMapCoordChange", "Bundle.Trivialization.continuousAlternatingMap", "Bundle.ContinuousAlternatingMap.vectorPrebundle"}
# JB406: Transitions in the continuous linear map bundle, Preferred charts on the continuous linear map bundle.
READABLE |= {"Bundle.Pretrivialization.continuousLinearMap", "Bundle.Pretrivialization.continuousLinearMapCoordChange", "Bundle.Trivialization.continuousLinearMap", "Bundle.ContinuousLinearMap.vectorPrebundle"}
# JB405: The product chart, Inverse and pulled back charts.
READABLE |= {"Bundle.Trivialization.prod", "Bundle.Trivialization.Prod.toFun'", "Bundle.Trivialization.Prod.invFun'", "Bundle.Trivialization.pullback"}
# JB404: Transitions in a vector prebundle, Trivializations induced by the atlas.
READABLE |= {"VectorPrebundle.coordChange", "VectorPrebundle.trivializationOfMemPretrivializationAtlas", "VectorPrebundle.toFiberPrebundle", "FiberPrebundle.trivializationOfMemPretrivializationAtlas", "Bundle.Trivial.trivialization", "Bundle.Trivial.homeomorphProd"}
# JB403: Linear transitions on overlaps, Preferred coordinates and the zero section.
READABLE |= {"Bundle.zeroSection", "VectorBundleCore.localTriv", "VectorBundleCore.toFiberBundleCore", "VectorBundleCore.localTrivAt", "VectorBundleCore.trivChange", "trivialVectorBundleCore"}
# JB402: Indices of a simplicial splitting, Coproducts of nondegenerate pieces.
READABLE |= {"CategoryTheory.SimplicialObject.Splitting.IndexSet.e", "CategoryTheory.SimplicialObject.Splitting.IndexSet.mk", "CategoryTheory.SimplicialObject.Splitting.desc", "CategoryTheory.SimplicialObject.Splitting.IndexSet.EqId", "CategoryTheory.SimplicialObject.Splitting.IndexSet.pull", "CategoryTheory.SimplicialObject.Splitting.IndexSet.epiComp", "CategoryTheory.SimplicialObject.Splitting.map", "CategoryTheory.SimplicialObject.Splitting.isColimit", "CategoryTheory.SimplicialObject.Split.natTransCofanInj"}
# JB401: Standard simplices and nerves, Faces and complementary faces.
READABLE |= {"SSet.stdSimplex.faceSingletonComplIso", "SSet.stdSimplex.facePairComplIso", "SSet.Augmented.stdSimplex", "SSet.stdSimplex.faceSingletonIso", "SSet.stdSimplex.isoNerve", "SSet.stdSimplex.facePairIso"}
# JB400: Composition relative to subcomplexes, Composition of homotopy classes.
READABLE |= {"SSet.RelativeMorphism.comp", "SSet.RelativeMorphism.Homotopy.ofEq", "SSet.RelativeMorphism.Homotopy.postcomp", "SSet.RelativeMorphism.Homotopy.precomp", "SSet.RelativeMorphism.Homotopy.refl", "SSet.RelativeMorphism.HomotopyClass.postcomp", "SSet.RelativeMorphism.HomotopyClass.precomp", "SSet.RelativeMorphism.ofSimplex₀"}
# JB399: Successive truncations, Skeleta and coskeleta.
READABLE |= {"SSet.Truncated.trunc", "SSet.skAdj", "SSet.Truncated.cosk.fullyFaithful", "SSet.Truncated.sk.fullyFaithful", "SSet.Truncated.uliftFunctor", "SSet.cosk", "SSet.sk", "SSet.truncationCompTrunc", "SSet.uliftFunctor"}
# JB398: The walking isomorphism, Coherent inverses in the nerve.
READABLE |= {"CategoryTheory.WalkingIso.zero", "CategoryTheory.WalkingIso.one", "CategoryTheory.WalkingIso.fromIso", "CategoryTheory.WalkingIso.equiv", "CategoryTheory.WalkingIso.iso", "CategoryTheory.WalkingIso.toIso", "SSet.coherentIso.homInvId", "SSet.coherentIso.invHomId", "SSet.coherentIso.invStructOfEqMapHom"}
# JB397: Simplex arrows and truncations, Ordered sets and the terminal simplex.
READABLE |= {"SimplexCategory.Truncated.inclusion", "SimplexCategory.Truncated.Hom.tr", "SimplexCategory.Truncated.incl", "SimplexCategory.skeletalFunctor", "SimplexCategory.Hom.mk", "SimplexCategory.toCat", "SimplexCategory.toPartOrd", "SimplexCategory.Hom.comp", "SimplexCategory.Truncated.inclCompInclusion", "SimplexCategory.isTerminalZero", "SimplexCategory.mkOfLeComp", "SimplexCategory.skeletalEquivalence", "SimplexCategory.topIsoZero"}
# JB396: Closed additive subgroups, The cone of finite additive quotients.
READABLE |= {"ProfiniteAddGrp.Hom.hom", "ProfiniteAddGrp.cone", "ProfiniteAddGrp.toFiniteQuotientFunctor", "ProfiniteAddGrp.proj", "ProfiniteAddGrp.ofClosedAddSubgroup"}
# JB395: Topological limits and colimits, The empty space and the one point space.
READABLE |= {"TopCat.isInitialPEmpty", "TopCat.limitCone", "TopCat.initialIsoPEmpty", "TopCat.isColimitCoconeOfForget", "TopCat.isLimitConeOfForget", "TopCat.isTerminalPUnit", "TopCat.limitConeIsLimit", "TopCat.terminalIsoPUnit"}
# JB394: The lower and upper topologies, The Scott and Lawson topologies.
READABLE |= {"Topology.WithLower.toDualHomeomorph", "Topology.WithLower.toLower", "Topology.WithLower.rec", "Topology.IsLower.withLowerHomeomorph", "Topology.WithUpper.toUpper", "Topology.WithUpper.rec", "Topology.IsUpper.withUpperHomeomorph", "Topology.WithScott.toScott", "Topology.WithScott.rec", "Topology.IsScott.withScottHomeomorph", "Topology.WithLawson.toLawson", "Topology.WithLawson.rec", "Topology.WithLawson.homeomorph"}
# JB393: Convergence on families of sets, Convergence on compact sets.
READABLE |= {"ContinuousLinearMap.toUniformConvergenceCLM", "CompactConvergenceCLM.piEquivL", "ContinuousLinearEquiv.compactConvergenceCLMCongr", "ContinuousLinearEquiv.uniformConvergenceCLMCongr", "UniformConvergenceCLM.piEquivL", "UniformConvergenceCLM.ofFun", "ContinuousLinearEquiv.compactConvergenceCLMCongrSL", "ContinuousLinearEquiv.uniformConvergenceCLMCongrSL", "ContinuousLinearMap.postcompCompactConvergenceCLM", "ContinuousLinearMap.postcompUniformConvergenceCLM", "ContinuousLinearMap.precompCompactConvergenceCLM", "ContinuousLinearMap.precompUniformConvergenceCLM"}
# JB392: Images of irreducible closed sets, Ordering the irreducible closed subsets.
READABLE |= {"TopologicalSpace.IrreducibleCloseds.map", "TopologicalSpace.IrreducibleCloseds.equivSubtype", "TopologicalSpace.IrreducibleCloseds.equivSubtype'", "TopologicalSpace.Closeds.gi", "TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding", "TopologicalSpace.IrreducibleCloseds.orderIsoSubtype", "TopologicalSpace.IrreducibleCloseds.orderIsoSubtype'"}
# JB391: Extension to Cauchy filters, Extension to the separated completion.
READABLE |= {"CauchyFilter.gen", "CauchyFilter.extend", "UniformSpace.Completion.mapEquiv", "UniformSpace.Completion.map₂", "UniformSpace.Completion.extension₂", "UniformSpace.Completion.UniformCompletion.completeEquivSelf", "UniformSpace.Completion.cPkg", "AbstractCompletion.ofComplete"}
# JB390: Homotopies and fundamental groupoids, The diagonal of a homotopy square.
READABLE |= {"ContinuousMap.Homotopy.uliftMap", "ContinuousMap.Homotopy.diagonalPath", "ContinuousMap.Homotopy.diagonalPath'", "ContinuousMap.Homotopy.prodToProdTopI", "ContinuousMap.Homotopy.hcast", "FundamentalGroupoidFunctor.homotopicMapsNatIso", "FundamentalGroupoidFunctor.equivOfHomotopyEquiv", "unitInterval.uhpath01"}
# JB389: Products of fundamental groupoids, Binary products of fundamental groupoids.
READABLE |= {"FundamentalGroupoidFunctor.piIso", "FundamentalGroupoidFunctor.piToPiTop", "FundamentalGroupoidFunctor.proj", "FundamentalGroupoidFunctor.coneDiscreteComp", "FundamentalGroupoidFunctor.piTopToPiCone", "FundamentalGroupoidFunctor.prodToProdTop", "FundamentalGroupoidFunctor.prodIso", "FundamentalGroupoidFunctor.projLeft", "FundamentalGroupoidFunctor.projRight"}
# JB388: Products of open additive subgroups, Inverse images and finite intersections.
READABLE |= {"OpenAddSubgroup.comap", "OpenAddSubgroup.prod", "OpenAddSubgroup.toOpens", "OpenAddSubgroup.iInfOfFinite"}
# JB387: Products of open subgroups, Inverse images and finite intersections.
READABLE |= {"OpenSubgroup.comap", "OpenSubgroup.prod", "OpenSubgroup.toOpens", "OpenSubgroup.iInfOfFinite"}
# JB386: Pointwise convergence of operators, Composition and products.
READABLE |= {"ContinuousLinearMap.toPointwiseConvergenceCLM", "PointwiseConvergenceCLM.equivWeakDual", "PointwiseConvergenceCLM.piEquivL", "PointwiseConvergenceCLM.coeLM", "PointwiseConvergenceCLM.coeLMₛₗ", "PointwiseConvergenceCLM.evalCLM", "PointwiseConvergenceCLM.precomp", "PointwiseConvergenceCLM.postcomp"}
# JB385: Algebra of germ evaluation, Slices and local conditions.
READABLE |= {"RestrictGermPredicate", "Filter.Germ.valueAddHom", "Filter.Germ.valueMulHom", "Filter.Germ.valueOrderRingHom", "Filter.Germ.valueRingHom", "Filter.Germ.valueₗ", "Filter.Germ.sliceLeft", "Filter.Germ.sliceRight"}
# JB384: Associativity of concatenation, Constant paths and retracing.
READABLE |= {"Path.Homotopy.reflSymmTrans", "Path.Homotopy.reflTrans", "Path.Homotopy.reflTransSymm", "Path.Homotopy.transAssoc", "Path.Homotopy.transRefl"}
# JB383: Loops and arrows, Moving the base point.
READABLE |= {"FundamentalGroupoid.equiv", "FundamentalGroupoid.toTop", "FundamentalGroupoid.fromPath", "FundamentalGroupoid.toPath", "FundamentalGroup.toPath", "FundamentalGroup.fromPath", "FundamentalGroup.toArrow", "FundamentalGroup.fromArrow", "FundamentalGroup.fundamentalGroupMulEquivOfPath", "FundamentalGroup.map", "FundamentalGroup.mapOfEq"}
# JB382: Transport of uniform convergence, Products and entourages.
READABLE |= {"UniformOnFun.ofFun", "UniformOnFun.gen", "UniformFun.basis", "UniformFun.uniformCore", "UniformOnFun.congrLeft", "UniformOnFun.congrRight", "UniformOnFun.uniformEquivPiComm", "UniformOnFun.uniformEquivProdArrow", "UniformOnFun.uniformEquivUniformFun"}
# JB381: Comparing two completions, Products of completions.
READABLE |= {"AbstractCompletion.extend", "AbstractCompletion.map", "AbstractCompletion.compare", "AbstractCompletion.map₂", "AbstractCompletion.compareEquiv", "AbstractCompletion.extend₂", "AbstractCompletion.mapEquiv", "AbstractCompletion.prod"}
# JB380: The profinite completion of an additive group, Open normal subgroups and finite quotients.
READABLE |= {"ProfiniteAddGrp.ProfiniteCompletion.etaFn", "ProfiniteAddGrp.ProfiniteCompletion.preimage", "ProfiniteAddGrp.ProfiniteCompletion.diagram", "ProfiniteAddGrp.ProfiniteCompletion.finiteAddGrpDiagram", "OpenNormalAddSubgroup.toFiniteIndexNormalAddSubgroup", "ProfiniteAddGrp.ProfiniteCompletion.quotientMap"}
# JB379: The profinite completion of an abstract group, Open normal subgroups and finite quotients.
READABLE |= {"ProfiniteGrp.ProfiniteCompletion.etaFn", "ProfiniteGrp.ProfiniteCompletion.preimage", "ProfiniteGrp.ProfiniteCompletion.diagram", "ProfiniteGrp.ProfiniteCompletion.finiteGrpDiagram", "OpenNormalSubgroup.toFiniteIndexNormalSubgroup", "ProfiniteGrp.ProfiniteCompletion.quotientMap"}
# JB378: Descending the edge assignment, Transformations defined on vertices.
READABLE |= {"SSet.Truncated.HomotopyCategory.lift", "SSet.Truncated.HomotopyCategory.mkNatTrans", "SSet.Truncated.HomotopyCategory.mkNatIso", "SSet.Truncated.HomotopyCategory.functorEquiv"}
# JB377: Objects and arrows in the nerve, The free category and its quotient.
READABLE |= {"SSet.OneTruncation₂.nerveEquiv", "SSet.OneTruncation₂.ofNerve₂.natIso", "SSet.OneTruncation₂.map", "SSet.OneTruncation₂.nerveHomEquiv", "SSet.Truncated.HomotopyCategory.quotientFunctor", "SSet.OneTruncation₂.ofNerve₂"}
# JB376: Extending maps to triangles, Faces and naturality.
READABLE |= {"SSet.Truncated.IsStrictSegal", "SSet.Truncated.liftOfStrictSegal.f₂", "SSet.Truncated.liftOfStrictSegal", "SSet.Truncated.liftOfStrictSegal.naturalityProperty", "SSet.Truncated.liftOfStrictSegal.app"}
# JB375: Transport around a loop, The opposite group of the covering action.
READABLE |= {"IsCoveringMap.monodromy", "IsCoveringMap.monodromyPerm", "IsQuotientCoveringMap.fundamentalGroupToMulOpposite", "IsAddQuotientCoveringMap.fundamentalGroupToMulOpposite", "IsCoveringMap.monodromyFunctor", "IsCoveringMap.liftPathQuotient", "IsAddQuotientCoveringMap.fundamentalGroupEquiv", "IsQuotientCoveringMap.fundamentalGroupEquiv"}
# JB374: Loops and their homotopies, The fundamental group and dimension zero.
READABLE |= {"GenLoop.fromLoop", "GenLoop.loopHomeo", "GenLoop.homotopyFrom", "GenLoop.homotopyTo", "genLoopEquivOfUnique", "HomotopyGroup.homotopyGroupOfUniqueMulEquivFundamentalGroup", "HomotopyGroup.pi1EquivFundamentalGroup", "HomotopyGroup.pi1MulEquivFundamentalGroup", "homotopyGroupEquivFundamentalGroup", "homotopyGroupEquivFundamentalGroupOfUnique", "homotopyGroupEquivZerothHomotopyOfIsEmpty"}
# JB373: Indexed products of paths, Two marked factors.
READABLE |= {"Path.Homotopic.prod", "Path.Homotopic.pi", "Path.Homotopic.proj", "Path.Homotopic.projLeft", "Path.Homotopic.projRight", "ContinuousMap.Homotopy.prod", "ContinuousMap.HomotopyRel.pi", "ContinuousMap.HomotopyRel.prod", "Path.Homotopic.piHomotopy", "Path.Homotopic.prodHomotopy"}
# JB372: Matching pairs and localizations, Total quotients and continuous functions.
READABLE |= {"TopCat.Presheaf.SubmonoidPresheaf.localizationPresheaf", "TopCat.Sheaf.objSupIsoProdEqLocus", "TopCat.Presheaf.SubmonoidPresheaf.toLocalizationPresheaf", "TopCat.Presheaf.submonoidPresheafOfStalk", "TopCat.Presheaf.toTotalQuotientPresheaf", "TopCat.Presheaf.totalQuotientPresheaf", "TopCat.continuousFunctions", "TopCat.commRingYoneda", "TopCat.continuousFunctions.map", "TopCat.continuousFunctions.pullback", "TopCat.presheafToTopCommRing"}
# JB371: The value of a germ, The sheaf of continuous sections.
READABLE |= {"TopCat.subsheafToTypes", "TopCat.stalkToFiber", "TopCat.continuousPrelocal", "TopCat.LocalPredicate.cocone", "TopCat.LocalPredicate.and", "TopCat.PrelocalPredicate.and", "TopCat.continuousLocal", "TopCat.isSection", "TopCat.subpresheafContinuousPrelocalIsoPresheafToTop", "TopCat.subpresheafToTypes.subtype"}
# JB370: Ultrafilter algebra laws, Compact Hausdorff spaces and free algebras.
READABLE |= {"Compactum.str", "compactumToCompHaus", "Compactum.forget", "Compactum.free", "Compactum.incl", "Compactum.join", "Compactum.ofTopologicalSpace", "Compactum.adj", "Compactum.homOfContinuous", "compactumToCompHausCompForget"}
# JB369: Transporting a valuation, Order and uniformity for equivalent valuations.
READABLE |= {"WithVal.congr", "WithVal.valueGroupOrderIso₀", "WithVal.valuation", "Valuation.IsEquiv.orderRingIso", "WithVal.map", "NumberField.RingOfIntegers.withValEquiv", "Valuation.IsEquiv.uniformEquiv", "WithVal.algEquiv", "WithVal.linearEquiv", "Rat.ringOfIntegersWithValEquiv", "WithVal.uniformEquiv"}
# JB368: The preferred chart of a bundle, Changes of charts and the atlas.
READABLE |= {"MemTrivializationAtlas", "FiberBundle.trivializationAt", "FiberBundleCore.proj", "FiberBundleCore.localTriv", "FiberBundleCore.localTrivAsPartialEquiv", "FiberBundleCore.localTrivAt", "FiberBundle.trivializationAt'", "FiberBundle.trivializationAtlas", "FiberBundle.trivializationAtlas'", "FiberBundleCore.trivChange"}
# JB367: Order preserving maps in two topologies, Order coordinates and duality.
READABLE |= {"Topology.WithUpperSet.map", "Topology.WithLowerSet.map", "Topology.IsLowerSet.WithLowerSetHomeomorph", "Topology.IsUpperSet.WithUpperSetHomeomorph", "Topology.WithLowerSet.ofLowerSetOrderIso", "Topology.WithUpperSet.ofUpperSetOrderIso", "Topology.WithLowerSet.toLowerSetOrderIso", "Topology.WithUpperSet.toDualHomeomorph", "Topology.WithUpperSet.toUpperSetOrderIso"}
# JB366: Subordinate opens and sieve arrows, Comparing the sheaf conditions.
READABLE |= {"TopCat.Presheaf.SheafCondition.OpensLeCover.index", "TopCat.Presheaf.SheafCondition.OpensLeCover.homToIndex", "TopCat.Presheaf.SheafCondition.opensLeCoverCocone", "TopCat.Presheaf.IsSheafOpensLeCover", "TopCat.Presheaf.generateEquivalenceOpensLe_functor'", "TopCat.Presheaf.generateEquivalenceOpensLe_inverse'", "TopCat.Presheaf.generateEquivalenceOpensLe", "TopCat.Presheaf.whiskerIsoMapGenerateCocone", "TopCat.Presheaf.isLimitOpensLeEquivGenerate₁", "TopCat.Presheaf.isLimitOpensLeEquivGenerate₂"}
# JB365: Comparing two cover diagrams, Gluing along an intersection.
READABLE |= {"TopCat.Presheaf.SheafCondition.pairwiseToOpensLeCover", "TopCat.Sheaf.interUnionPullbackCone", "TopCat.Presheaf.SheafCondition.pairwiseToOpensLeCoverObj", "TopCat.Presheaf.IsSheafPairwiseIntersections", "TopCat.Sheaf.interUnionPullbackConeLift", "TopCat.Presheaf.IsSheafPreservesLimitPairwiseIntersections", "TopCat.Presheaf.SheafCondition.pairwiseDiagramIso", "TopCat.Presheaf.SheafCondition.pairwiseToOpensLeCoverMap", "TopCat.Sheaf.isProductOfDisjoint", "TopCat.Presheaf.SheafCondition.pairwiseCoconeIso", "TopCat.Presheaf.isLimitOpensLeCoverEquivPairwise", "TopCat.Sheaf.isLimitPullbackCone"}
# JB364: The distinguished face in a product of simplices, Vertex insertion and the weak rank.
READABLE |= {"SSet.prodStdSimplex.pairingCore.IsIndex", "SSet.prodStdSimplex.pairingCore.IsType₂", "SSet.prodStdSimplex.pairingCore.min", "SSet.prodStdSimplex.pairingCore.IsType₂.φ", "SSet.prodStdSimplex.pairingCore.IsIndex.δ", "SSet.prodStdSimplex.pairingCore.IsType₂.type₁", "SSet.prodStdSimplex.pairingCore.IsIndex.type₁", "SSet.prodStdSimplex.pairingCore.finset", "SSet.prodStdSimplex.pairingCore.Type₁.δ", "SSet.prodStdSimplex.pairingCore", "SSet.prodStdSimplex.pairing", "SSet.prodStdSimplex.weakRankFunction"}
# JB363: The two classes of paired simplices, Passing between indexed and ordinary pairings.
READABLE |= {"SSet.Subcomplex.PairingCore.AncestralRel", "SSet.Subcomplex.PairingCore.type₁", "SSet.Subcomplex.PairingCore.type₂", "SSet.Subcomplex.PairingCore.IsRegular", "SSet.Subcomplex.PairingCore.II", "SSet.Subcomplex.PairingCore.IsInner", "SSet.Subcomplex.PairingCore.I", "SSet.Subcomplex.PairingCore.equivII", "SSet.Subcomplex.PairingCore.equivI", "SSet.Subcomplex.Pairing.pairingCore"}
# JB362: Characters of projective matrices, Projective classes over the complex numbers.
READABLE |= {"Matrix.ProjectiveSpecialLinearGroup.toPGL", "Matrix.ProjGenLinGroup.map", "Matrix.ProjGenLinGroup.lift", "Matrix.ProjGenLinGroup.signDet", "Matrix.ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed", "Matrix.ProjectiveSpecialLinearGroup.isoPSLOfAlgClosedOfNonempty"}
# JB361: Transvections in the special linear group, Invertible matrices and coordinate actions.
READABLE |= {"Matrix.TransvectionStruct.inv", "Matrix.TransvectionStruct.toSpecialLinearGroup", "Matrix.TransvectionStruct.sumInl", "Matrix.TransvectionStruct.reindexEquiv", "Matrix.GeneralLinearGroup.toLin", "Matrix.GeneralLinearGroup.mk'", "Matrix.GeneralLinearGroup.toLin'", "Matrix.toLinearEquiv'"}
# JB360: Block triangular matrices, Invertibility and Schur complements.
READABLE |= {"Matrix.fromBlocksZero₂₁InvertibleEquiv", "Matrix.fromBlocksZero₁₂InvertibleEquiv", "Matrix.invertibleOfFromBlocksZero₂₁Invertible", "Matrix.invertibleOfFromBlocksZero₁₂Invertible", "Matrix.invertibleEquivFromBlocks₁₁Invertible", "Matrix.invertibleEquivFromBlocks₂₂Invertible", "Matrix.invertibleEquivDetInvertible", "Matrix.transposeInvertibleEquivInvertible", "Matrix.submatrixEquivInvertibleEquivInvertible", "Matrix.diagonalInvertibleEquivInvertible"}
# JB359: Additive volumes from measures, Additivity on partitions.
READABLE |= {"MeasureTheory.Measure.toBoxAdditive", "BoxIntegral.BoxAdditiveMap.toSMul", "BoxIntegral.BoxAdditiveMap.restrict", "BoxIntegral.BoxAdditiveMap.map", "BoxIntegral.BoxAdditiveMap.upperSubLower", "BoxIntegral.Integrable.toBoxAdditive", "BoxIntegral.BoxAdditiveMap.ofMapSplitAdd"}
# JB358: Integration parameters and filters, Bases and refinement of integrals.
READABLE |= {"BoxIntegral.HasIntegral", "BoxIntegral.IntegrationParams.MemBaseSet", "BoxIntegral.IntegrationParams.RCond", "BoxIntegral.IntegrationParams.toFilter", "BoxIntegral.IntegrationParams.toFilterDistortion", "BoxIntegral.IntegrationParams.toFilterDistortioniUnion", "BoxIntegral.IntegrationParams.equivProd", "BoxIntegral.IntegrationParams.isoProd"}
# JB357: The special linear group on coordinates, Change of coordinates and scalar extension.
READABLE |= {"SpecialLinearGroup.toLinearEquiv", "SpecialLinearGroup.centerEquivRootsOfUnity", "SpecialLinearGroup.congr_linearEquiv", "SpecialLinearGroup.toGeneralLinearGroup", "Matrix.SpecialLinearGroup.toLin_equiv", "Matrix.SpecialLinearGroup.toLin'_equiv", "SpecialLinearGroup.baseChange", "SpecialLinearGroup.centerEquivRootsOfUnity_invFun", "SpecialLinearGroup.dualMap"}
# JB356: Homogeneous coordinates, Lifts of affine maps.
READABLE |= {"Homogenization.ofVector", "Homogenization.lift", "Homogenization.map", "Homogenization.weight", "Homogenization.congr", "Homogenization.toProd", "Homogenization.liftₗ"}
# JB355: Descent from the truncated nerve, The nerve adjunction.
READABLE |= {"SSet.Truncated.liftOfStrictSegal.f₂", "SSet.Truncated.HomotopyCategory.homToNerveMk", "CategoryTheory.nerve.functorOfNerveMap", "SSet.Truncated.HomotopyCategory.descOfTruncation", "SSet.Truncated.liftOfStrictSegal", "CategoryTheory.nerveAdjunction", "SSet.Truncated.liftOfStrictSegal.naturalityProperty", "CategoryTheory.nerve.fullyFaithfulNerveFunctor₂", "CategoryTheory.nerveFunctorCompHoFunctorIso", "SSet.Truncated.HomotopyCategory.functorEquiv", "SSet.Truncated.liftOfStrictSegal.app", "SSet.Truncated.nerve₂Adj"}
# JB354: Finite stages of a light profinite space, Universal properties of the extended diagram.
READABLE |= {"LightProfinite.Extend.functor", "LightProfinite.Extend.functorOp", "LightProfinite.Extend.cone", "LightProfinite.Extend.cocone", "LightProfinite.Extend.isLimitCone", "LightProfinite.Extend.isColimitCocone", "LightProfinite.fintypeDiagram'", "LightProfinite.diagram'", "LightProfinite.asLimitCone'", "LightProfinite.asLimit'", "LightProfinite.lim'"}
# JB353: Finite stages of a profinite space, Universal properties of the extended diagram.
READABLE |= {"Profinite.Extend.functor", "Profinite.Extend.functorOp", "Profinite.Extend.cone", "Profinite.Extend.cocone", "Profinite.Extend.isLimitCone", "Profinite.Extend.isColimitCocone", "Profinite.fintypeDiagram'", "Profinite.diagram'", "Profinite.asLimitCone'", "Profinite.asLimit'", "Profinite.lim'"}
# JB352: Intersections and inverse images, The two adjoints to inverse image.
READABLE |= {"TopologicalSpace.OpenNhds.inclusion", "TopologicalSpace.OpenNhds.map", "IsOpenMap.functorNhds", "Topology.IsInducing.functorNhds", "TopologicalSpace.OpenNhds.inclusionMapIso", "IsOpenMap.adjunctionNhds", "TopologicalSpace.OpenNhds.infLELeft", "TopologicalSpace.OpenNhds.infLERight", "Topology.IsInducing.adjunctionNhds", "Topology.IsOpenEmbedding.adjunctionNhds", "Topology.IsOpenEmbedding.functorNhds"}
# JB351: Products and coproducts of spaces, Binary comparisons.
READABLE |= {"TopCat.prodIsoProd", "TopCat.sigmaIsoSigma", "TopCat.piFan", "TopCat.piIsoPi", "TopCat.prodFst", "TopCat.prodSnd", "TopCat.piπ", "TopCat.sigmaCofan", "TopCat.sigmaι", "TopCat.binaryCofan", "TopCat.prodBinaryFan"}
# JB350: Transporting an equivalence, Units and counits of the transported equivalence.
READABLE |= {"AlgebraicTopology.DoldKan.Compatibility.equivalence", "AlgebraicTopology.DoldKan.Compatibility.equivalence₁", "AlgebraicTopology.DoldKan.Compatibility.equivalence₂", "AlgebraicTopology.DoldKan.Compatibility.υ", "AlgebraicTopology.DoldKan.Compatibility.equivalenceCounitIso", "AlgebraicTopology.DoldKan.Compatibility.equivalenceUnitIso", "AlgebraicTopology.DoldKan.Compatibility.equivalence₀", "AlgebraicTopology.DoldKan.Compatibility.equivalence₁CounitIso", "AlgebraicTopology.DoldKan.Compatibility.equivalence₁UnitIso", "AlgebraicTopology.DoldKan.Compatibility.equivalence₂CounitIso", "AlgebraicTopology.DoldKan.Compatibility.equivalence₂UnitIso", "AlgebraicTopology.DoldKan.Compatibility.τ₀", "AlgebraicTopology.DoldKan.Compatibility.τ₁"}
# JB349: Products of continuous algebra maps, Restrictions of algebra maps.
READABLE |= {"Subalgebra.valA", "ContinuousAlgHom.prod", "ContinuousAlgHom.fst", "ContinuousAlgHom.snd", "ContinuousAlgHom.codRestrict", "ContinuousAlgHom.copy", "ContinuousAlgHom.prodMap", "ContinuousAlgHom.restrictScalars", "ContinuousAlgHom.prodEquiv", "ContinuousAlgHom.rangeRestrict", "ContinuousAlgHom.toAlgHomMonoidHom"}
# JB348: Finite coproducts of spaces, Pullbacks of compact spaces.
READABLE |= {"CompHausLike.HasExplicitFiniteCoproducts", "CompHausLike.HasExplicitPullbacks", "CompHausLike.HasExplicitPullback", "CompHausLike.HasExplicitFiniteCoproduct", "CompHausLike.HasExplicitPullbacksOfInclusions", "CompHausLike.finiteCoproduct.ι", "CompHausLike.pullback.lift", "CompHausLike.pullback.cone", "CompHausLike.finiteCoproduct.desc", "CompHausLike.finiteCoproduct.cofan", "CompHausLike.finiteCoproduct.isColimit", "CompHausLike.pullback.isLimit", "CompHausLike.isTerminalPUnit"}
# JB347: Continuous bijections between compact Hausdorff spaces, Forgetting a property of spaces.
READABLE |= {"CompHausLike.HasProp", "CompHausLike.compHausLikeToTop", "CompHausLike.const", "CompHausLike.toCompHausLike", "CompHausLike.homeoOfIso", "CompHausLike.isoOfHomeo", "CompHausLike.isoEquivHomeo", "CompHausLike.isoOfBijective", "CompHausLike.fullyFaithfulCompHausLikeToTop", "CompHausLike.fullyFaithfulToCompHausLike", "CompHausLike.ofHom"}
# JB346: Filling a spine in a nerve, Truncations and uniqueness of fillers.
READABLE |= {"SSet.Truncated.IsStrictSegal", "SSet.StrictSegalCore.spineToSimplex", "SSet.Truncated.StrictSegal.spineEquiv", "SSet.StrictSegal.spineToDiagonal", "SSet.Truncated.StrictSegal.spineToDiagonal", "SSet.StrictSegal.spineEquiv", "CategoryTheory.Nerve.strictSegal", "SSet.StrictSegal.ofIsStrictSegal", "SSet.StrictSegalCore.spineToSimplexAux", "SSet.Truncated.StrictSegal.ofIsStrictSegal"}
# JB345: Edges of a path, Subpaths and spines.
READABLE |= {"SSet.Path.arrow", "SSet.Truncated.Path.arrow", "SSet.Path.interval", "SSet.Path.map", "SSet.stdSimplex.spineId", "SSet.Truncated.Path.interval", "SSet.Truncated.Path.map", "SSet.Subcomplex.liftPath", "SSet.Truncated.Path.mk₂", "SSet.horn.spineId"}
# JB344: Transport of triangles, Identities and inverses.
READABLE |= {"SSet.Edge.ofTruncated", "SSet.Edge.CompStruct.toTruncated", "SSet.Edge.CompStruct.ofTruncated", "SSet.Edge.CompStruct.ofEq", "SSet.Edge.CompStruct.mk", "SSet.Edge.CompStruct.map", "SSet.Edge.CompStruct.toSubcomplex", "SSet.Edge.CompStruct.idComp", "SSet.Edge.CompStruct.compId", "SSet.Edge.CompStruct.idCompId", "SSet.Edge.InvStruct.invStructId", "SSet.Edge.InvStruct.invStructInv", "SSet.Edge.InvStruct.ofEq"}
# JB343: Products in the homotopy category, Comparison isomorphisms.
READABLE |= {"SSet.Truncated.Edge.tensor", "SSet.Truncated.Edge.CompStruct.tensor", "SSet.Truncated.HomotopyCategory.BinaryProduct.functor", "SSet.Truncated.HomotopyCategory.BinaryProduct.inverse", "SSet.Truncated.HomotopyCategory.BinaryProduct.curriedInverse", "SSet.Truncated.HomotopyCategory.BinaryProduct.equivalence", "SSet.Truncated.HomotopyCategory.BinaryProduct.iso", "SSet.Truncated.HomotopyCategory.BinaryProduct.functorCompInverseIso", "SSet.Truncated.HomotopyCategory.BinaryProduct.inverseCompFunctorIso", "SSet.Truncated.HomotopyCategory.BinaryProduct.mapHomotopyCategoryProdIdCompInverseIso", "SSet.Truncated.HomotopyCategory.BinaryProduct.idProdMapHomotopyCategoryCompInverseIso", "SSet.Truncated.HomotopyCategory.BinaryProduct.inverseCompMapHomotopyCategoryFstIso", "SSet.Truncated.HomotopyCategory.BinaryProduct.inverseCompMapHomotopyCategorySndIso"}
# JB342: Ranked simplicial cells, Attachment along horns.
READABLE |= {"SSet.Subcomplex.Pairing.RankFunction.Cell.dim", "SSet.Subcomplex.Pairing.RankFunction.filtration", "SSet.Subcomplex.Pairing.RankFunction.sigmaStdSimplex", "SSet.Subcomplex.Pairing.RankFunction.sigmaHorn", "SSet.Subcomplex.Pairing.RankFunction.Cell.horn", "SSet.Subcomplex.Pairing.RankFunction.m", "SSet.Subcomplex.Pairing.RankFunction.Cell.ιSigmaStdSimplex", "SSet.Subcomplex.Pairing.RankFunction.Cell.map", "SSet.Subcomplex.Pairing.RankFunction.b", "SSet.Subcomplex.Pairing.RankFunction.t", "SSet.Subcomplex.Pairing.RankFunction.Cell.mapToSucc", "SSet.Subcomplex.Pairing.RankFunction.Cell.ιSigmaHorn", "SSet.Subcomplex.Pairing.RankFunction.Cell.mapHorn", "SSet.Subcomplex.Pairing.RankFunction.Cell.index", "SSet.Subcomplex.Pairing.RankFunction.Cell.type₁", "SSet.Subcomplex.Pairing.RankFunction.Cell.type₂", "SSet.Subcomplex.Pairing.RankFunction.mapN", "SSet.Subcomplex.Pairing.RankFunction.basicCell", "SSet.Subcomplex.Pairing.RankFunction.relativeCellComplex"}
# JB341: Relative skeletons, Simplicial cell attachments.
READABLE |= {"SSet.relativeCellComplexOfMono.sigmaStdSimplex", "SSet.relativeCellComplexOfMono.sigmaBoundary", "SSet.relativeCellComplexOfMono.b", "SSet.relativeCellComplexOfMono.Cell.ιSigmaStdSimplex", "SSet.relativeCellComplexOfMono.l", "SSet.relativeCellComplexOfMono.t", "SSet.relativeCellComplexOfMono.r", "SSet.relativeCellComplexOfMono.Cell.map", "SSet.relativeCellComplexOfMono.Cell.ιSigmaBoundary", "SSet.skeletonOfMono", "SSet.relativeCellComplexOfMono", "SSet.relativeCellComplex", "SSet.relativeCellComplexCellsEquiv"}
# JB340: Clifford algebras in low dimension, Quaternion generators.
READABLE |= {"CliffordAlgebraComplex.ofComplex", "CliffordAlgebraComplex.toComplex", "CliffordAlgebraQuaternion.ofQuaternion", "CliffordAlgebraQuaternion.toQuaternion", "CliffordAlgebraQuaternion.quaternionBasis", "CliffordAlgebraComplex.equiv", "CliffordAlgebraDualNumber.equiv", "CliffordAlgebraQuaternion.equiv", "CliffordAlgebraRing.equiv"}
# JB339: The projective tensor seminorm, Continuous maps on tensor products.
READABLE |= {"PiTensorProduct.mapL", "PiTensorProduct.projectiveSeminormAux", "PiTensorProduct.tprodL", "PiTensorProduct.liftIsometry", "PiTensorProduct.liftEquiv", "PiTensorProduct.mapLMultilinear", "PiTensorProduct.projectiveSeminorm", "PiTensorProduct.mapLMonoidHom", "PiTensorProduct.mapLIncl"}
# JB338: Polygonal triangle boundaries, Affine weights with the circumcenter.
READABLE |= {"Affine.Simplex.pointsWithCircumcenter", "Affine.Triangle.toPolygon", "Affine.Simplex.centroidWeightsWithCircumcenter", "Polygon.toTriangle", "Affine.Simplex.circumcenterWeightsWithCircumcenter", "Affine.Simplex.pointWeightsWithCircumcenter", "Affine.Simplex.reflectionCircumcenterWeightsWithCircumcenter", "Polygon.HasNondegenerateEdges", "Polygon.edgePath", "Polygon.edgeSet", "Affine.Simplex.pointIndexEmbedding", "Polygon.boundary", "Polygon.HasNondegenerateVertices"}
# JB337: Smooth functions on open sets, Constant maps and pairs.
READABLE |= {"ContMDiffMap.comp", "ContMDiffMap.id", "ContMDiffMap.coeFnAddMonoidHom", "ContMDiffMap.coeFnAlgHom", "ContMDiffMap.coeFnLinearMap", "ContMDiffMap.coeFnMonoidHom", "ContMDiffMap.coeFnRingHom", "ContMDiffMap.C", "ContMDiffMap.compLeftRingHom", "ContMDiffMap.const", "ContMDiffMap.evalRingHom", "ContMDiffMap.fst", "ContMDiffMap.prodMk", "ContMDiffMap.restrictAddMonoidHom", "ContMDiffMap.restrictMonoidHom", "ContMDiffMap.restrictRingHom", "ContMDiffMap.snd"}
# JB336: The positive roots of type G two, The complete root list.
READABLE |= {"RootPairing.EmbeddedG2.allRoots", "RootPairing.EmbeddedG2.shortAddLong", "RootPairing.EmbeddedG2.threeShortAddLong", "RootPairing.EmbeddedG2.threeShortAddTwoLong", "RootPairing.EmbeddedG2.twoShortAddLong", "RootPairing.EmbeddedG2.indexEquivAllRoots", "RootPairing.EmbeddedG2.shortAddLongRoot", "RootPairing.EmbeddedG2.threeShortAddLongRoot", "RootPairing.EmbeddedG2.threeShortAddTwoLongRoot", "RootPairing.EmbeddedG2.twoShortAddLongRoot", "RootPairing.EmbeddedG2.basis"}
# JB335: Root system representations, Composition and reflection on roots.
READABLE |= {"RootPairing.Equiv.coweightEquiv", "RootPairing.Equiv.reflection", "RootPairing.Equiv.comp", "RootPairing.Equiv.id", "RootPairing.Equiv.coweightHom", "RootPairing.Equiv.symm", "RootPairing.Equiv.weightHom", "RootPairing.Equiv.indexHom", "RootPairing.Equiv.toEndUnit", "RootPairing.Equiv.mk'", "RootPairing.Hom.comp", "RootPairing.Hom.id", "RootPairing.Hom.coweightHom", "RootPairing.Hom.weightHom", "RootPairing.Hom.indexHom"}
# JB334: Successive truncations, Skeleton and coskeleton.
READABLE |= {"CategoryTheory.SimplicialObject.Truncated.cosk", "CategoryTheory.SimplicialObject.truncation", "CategoryTheory.SimplicialObject.Truncated.sk", "CategoryTheory.SimplicialObject.coskAdj", "CategoryTheory.SimplicialObject.Truncated.trunc", "CategoryTheory.SimplicialObject.skAdj", "CategoryTheory.SimplicialObject.Truncated.cosk.fullyFaithful", "CategoryTheory.SimplicialObject.Truncated.sk.fullyFaithful", "CategoryTheory.SimplicialObject.Truncated.whiskering", "CategoryTheory.SimplicialObject.diagonal", "CategoryTheory.SimplicialObject.truncationCompTrunc", "CategoryTheory.CosimplicialObject.Truncated.trunc", "CategoryTheory.CosimplicialObject.truncation", "CategoryTheory.CosimplicialObject.Truncated.whiskering", "CategoryTheory.CosimplicialObject.truncationCompTrunc"}
# JB333: Restrictions of simplicial horn maps, Gluing the two inner horns.
READABLE |= {"SSet.horn.IsCompatible", "SSet.horn₃₁.desc", "SSet.horn₃₁.desc.multicofork", "SSet.horn₃₂.desc", "SSet.horn₃₂.desc.multicofork", "SSet.horn₃₁.ι₀", "SSet.horn₃₁.ι₂", "SSet.horn₃₁.ι₃", "SSet.horn₃₂.ι₀", "SSet.horn₃₂.ι₁", "SSet.horn₃₂.ι₃", "SSet.horn₂₀.ι₀₁", "SSet.horn₂₀.ι₀₂", "SSet.horn₂₁.ι₀₁", "SSet.horn₂₁.ι₁₂", "SSet.horn₂₂.ι₀₂", "SSet.horn₂₂.ι₁₂"}
# JB332: Edges between pointed vertices, Multiplication witnesses for simplices.
READABLE |= {"SSet.PtSimplex.equiv₀", "SSet.PtSimplex.op", "SSet.PtSimplex.RelStruct₀.equiv₀", "SSet.PtSimplex.opEquiv", "SSet.PtSimplex.relStructCastSuccEquivMulStruct", "SSet.PtSimplex.relStructSuccEquivMulStruct", "SSet.PtSimplex.MulStruct.mulOne", "SSet.PtSimplex.MulStruct.oneMul", "SSet.PtSimplex.MulStruct.op", "SSet.PtSimplex.MulStruct.unop", "SSet.PtSimplex.RelStruct.copy", "SSet.PtSimplex.RelStruct.ofEq", "SSet.PtSimplex.RelStruct.refl", "SSet.PtSimplex.unop"}
# JB331: From finite sequences to tuples, Bounded functions and tuple transformations.
READABLE |= {"WithLp.linearEquiv", "WithLp.addEquiv", "WithLp.map", "LinearEquiv.withLpCongr", "WithLp.congr", "AddEquiv.lpBCF", "Equiv.lpPiLp", "AddEquiv.lpPiLp", "AlgEquiv.lpBCF", "LinearMap.withLpMap", "RingEquiv.lpBCF", "lpBCFₗᵢ", "lpPiLpₗᵢ"}
# JB330: Test functions on open sets, Derivatives and test function integration.
READABLE |= {"TestFunction.fderivCLM", "TestFunction.integralAgainstBilinCLM", "TestFunction.monoCLM", "TestFunction.toBoundedContinuousFunctionCLM", "TestFunction.limitCLM", "TestFunction.mkCLM", "TestFunction.ofSupportedInCLM", "TestFunction.postcompCLM"}
# JB329: Coordinates for the weak operator topology, Separate continuity of composition.
READABLE |= {"ContinuousLinearMapWOT.inducingFn", "ContinuousLinearMapWOT.id", "ContinuousLinearMapWOT.addEquiv", "ContinuousLinearMapWOT.algEquiv", "ContinuousLinearMapWOT.equiv", "ContinuousLinearMapWOT.linearEquiv", "ContinuousLinearMapWOT.ringEquiv", "ContinuousLinearMapWOT.postcompCLM", "ContinuousLinearMapWOT.precompCLM", "ContinuousLinearMap.WOTofCLM"}
# JB328: Multilinear composition by blocks, Ordered partitions of a finite set.
READABLE |= {"OrderedFinpartition.applyOrderedFinpartition", "OrderedFinpartition.index", "OrderedFinpartition.compAlongOrderedFinpartition", "OrderedFinpartition.extendMiddle", "OrderedFinpartition.atomic", "OrderedFinpartition.extendLeft", "OrderedFinpartition.compAlongOrderedFinpartitionL", "OrderedFinpartition.extend", "OrderedFinpartition.invEmbedding", "OrderedFinpartition.compAlongOrderedFinpartitionₗ", "OrderedFinpartition.embSigma", "OrderedFinpartition.eraseLeft", "OrderedFinpartition.extendEquiv", "OrderedFinpartition.equivSigma", "OrderedFinpartition.eraseMiddle"}
# JB327: Operator matrix entries, Transport of operator matrices.
READABLE |= {"CStarMatrix.toCLM", "CStarMatrix.ofMatrix", "CStarMatrix.mapₗ", "CStarMatrix.reindexₐ", "CStarMatrix.toCLMNonUnitalAlgHom", "CStarMatrix.mapₙₐ", "CStarMatrix.ofMatrixL", "CStarMatrix.ofMatrixStarAlgEquiv", "CStarMatrix.reindexₗ", "CStarMatrix.transpose", "CStarMatrix.ofMatrixRingEquiv", "CStarMatrix.ofMatrixₗ", "CStarMatrix.toOneByOne"}
# JB326: Coordinates in finite normed powers, Regrouping finite normed powers.
READABLE |= {"PiLp.single", "PiLp.continuousLinearEquiv", "PiLp.basisFun", "PiLp.proj", "PiLp.equivOfUnique", "PiLp.homeomorph", "PiLp.sumPiLpEquivProdLpPiLp", "PiLp.uniformEquiv", "PiLp.projₗ", "PiLp.equivₗᵢ", "LinearIsometryEquiv.piLpCongrLeft", "LinearIsometryEquiv.piLpCongrRight", "LinearIsometryEquiv.piLpCurry"}
# JB325: Transport of presheaves, Pullback of presheaves.
READABLE |= {"TopCat.Presheaf.pullback", "TopCat.Presheaf.restrictOpen", "TopCat.Presheaf.presheafEquivOfIso", "TopCat.Presheaf.pullbackPushforwardAdjunction", "TopCat.Presheaf.pullbackObjObjOfImageOpen", "TopCat.Presheaf.pushforwardEq", "TopCat.Presheaf.Pushforward.id", "TopCat.Presheaf.Pushforward.comp", "TopCat.Presheaf.pushforwardToOfIso", "TopCat.Presheaf.toPushforwardOfIso", "TopCat.Presheaf.restrict", "TopCat.Presheaf.pullbackHomIsoPushforwardInv", "TopCat.Presheaf.pullbackInvIsoPushforwardHom", "IsOpenMap.pullbackObjIso", "IsOpenMap.pullbackIso"}
# JB324: Inclusions of opens, Adjoints to inverse image.
READABLE |= {"IsOpenMap.adjunction", "Topology.IsInducing.functorObj", "TopologicalSpace.Opens.leSupr", "Topology.IsInducing.functor", "TopologicalSpace.Opens.inclusionTopIso", "TopologicalSpace.Opens.mapIso", "IsOpenMap.functorMap", "TopologicalSpace.Opens.infLELeft", "TopologicalSpace.Opens.mapComp", "TopologicalSpace.Opens.mapId", "TopCat.Hom.frameHom", "TopologicalSpace.Opens.leTop", "TopologicalSpace.Opens.botLE", "TopologicalSpace.Opens.infLERight", "TopologicalSpace.Opens.leMapTop", "Topology.IsInducing.adjunction", "Topology.IsInducing.opensGI"}
# JB323: Isometries of orthogonal sums, Quadratic isometries in coordinates.
READABLE |= {"QuadraticMap.Isometry.fst", "QuadraticMap.Isometry.inl", "QuadraticMap.Isometry.inr", "QuadraticMap.Isometry.proj", "QuadraticMap.Isometry.single", "QuadraticMap.Isometry.snd", "QuadraticMap.IsometryEquiv.refl", "QuadraticMap.IsometryEquiv.trans", "QuadraticMap.IsometryEquiv.prodComm", "QuadraticMap.IsometryEquiv.prodProdProdComm", "QuadraticMap.IsometryEquiv.pi", "QuadraticMap.IsometryEquiv.prod", "QuadraticForm.isometryEquivWeightedSumSquares", "QuadraticForm.isometryEquivWeightedSumSquaresWeightedSumSquares", "QuadraticForm.weightedSumSquaresCongr", "QuadraticMap.isometryEquivBasisRepr", "QuadraticMap.isometryEquivOfCompLinearEquiv"}
# JB322: Affine motions and their linear parts, Restriction of affine isometries.
READABLE |= {"AffineIsometryEquiv.trans", "AffineIsometryEquiv.toContinuousAffineEquiv", "AffineIsometryEquiv.linearIsometryEquiv", "AffineIsometryEquiv.toIsometryEquiv", "AffineIsometryEquiv.toHomeomorph", "AffineIsometryEquiv.vaddConst", "AffineIsometryEquiv.constVAdd", "AffineIsometryEquiv.constVSub", "AffineIsometryEquiv.mk'", "AffineIsometryEquiv.ofEq", "AffineIsometryEquiv.ofTop", "LinearIsometryEquiv.toAffineIsometryEquiv", "AffineSubspace.equivMapOfInjective"}
# JB321: Coverings by sets of finite measure, Spanning sets under domination and products.
READABLE |= {"MeasureTheory.Measure.FiniteSpanningSetsIn.disjointed", "MeasureTheory.Measure.FiniteSpanningSetsIn.mono", "MeasureTheory.Measure.FiniteSpanningSetsIn.mono'", "MeasureTheory.Measure.FiniteSpanningSetsIn.ofLE", "MeasureTheory.Measure.FiniteSpanningSetsIn.pi", "MeasureTheory.Measure.FiniteSpanningSetsIn.prod", "MeasureTheory.Measure.finiteSpanningSetsInOpen'", "MeasureTheory.Measure.toFiniteSpanningSetsIn", "MeasureTheory.Measure.finiteSpanningSetsInCompact", "MeasureTheory.Measure.finiteSpanningSetsInOpen", "MeasureTheory.Measure.finiteSpanningSetsIn_volumeIoiPow_range_Iio", "Real.finiteSpanningSetsInIooRat"}
# JB320: The equalizer condition on an open family, Comparing cones over overlaps.
READABLE |= {"TopCat.Presheaf.SheafConditionEqualizerProducts.diagram", "TopCat.Presheaf.SheafConditionEqualizerProducts.piOpens", "TopCat.Presheaf.SheafConditionEqualizerProducts.piInters", "TopCat.Presheaf.SheafConditionEqualizerProducts.leftRes", "TopCat.Presheaf.SheafConditionEqualizerProducts.rightRes", "TopCat.Presheaf.SheafConditionEqualizerProducts.fork", "TopCat.Presheaf.SheafConditionEqualizerProducts.res", "TopCat.Presheaf.SheafConditionEqualizerProducts.diagram.isoOfIso", "TopCat.Presheaf.SheafConditionEqualizerProducts.fork.isoOfIso", "TopCat.Presheaf.SheafConditionEqualizerProducts.piInters.isoOfIso", "TopCat.Presheaf.SheafConditionEqualizerProducts.piOpens.isoOfIso", "TopCat.Presheaf.SheafConditionPairwiseIntersections.coneEquivFunctor", "TopCat.Presheaf.SheafConditionPairwiseIntersections.coneEquivInverse", "TopCat.Presheaf.SheafConditionPairwiseIntersections.coneEquiv", "TopCat.Presheaf.SheafConditionPairwiseIntersections.coneEquivCounitIso", "TopCat.Presheaf.SheafConditionPairwiseIntersections.coneEquivFunctorObj", "TopCat.Presheaf.SheafConditionPairwiseIntersections.coneEquivInverseObj", "TopCat.Presheaf.SheafConditionPairwiseIntersections.coneEquivUnitIso", "TopCat.Presheaf.SheafConditionPairwiseIntersections.coneEquivUnitIsoApp", "TopCat.Presheaf.SheafConditionPairwiseIntersections.isLimitMapConeOfIsLimitSheafConditionFork", "TopCat.Presheaf.SheafConditionPairwiseIntersections.isLimitSheafConditionForkOfIsLimitMapCone", "TopCat.Presheaf.IsSheafEqualizerProducts"}
# JB319: Skyscraper stalks, The stalk adjunction.
READABLE |= {"skyscraperPresheaf", "skyscraperPresheafFunctor", "SkyscraperPresheafFunctor.map'", "StalkSkyscraperPresheafAdjunctionAuxs.fromStalk", "StalkSkyscraperPresheafAdjunctionAuxs.toSkyscraperPresheaf", "skyscraperPresheafStalkOfSpecializes", "skyscraperPresheafCocone", "skyscraperPresheafCoconeOfSpecializes", "skyscraperSheafFunctor", "StalkSkyscraperPresheafAdjunctionAuxs.counit", "StalkSkyscraperPresheafAdjunctionAuxs.unit", "isTerminalSkyscraperSheafObjObjOfNotMem", "skyscraperPresheafCoconeIsColimitOfNotSpecializes", "skyscraperPresheafCoconeIsColimitOfSpecializes", "skyscraperPresheafStalkAdjunction", "skyscraperPresheafStalkOfNotSpecializes", "skyscraperPresheafStalkOfNotSpecializesIsTerminal", "skyscraperSheafForgetAdjunction", "stalkSkyscraperSheafAdjunction"}
# JB318: Topologies generated by test spaces, Comparing two categories of spaces.
READABLE |= {"GeneratedByTopCat.toTopCat", "GeneratedByTopCat.adj", "GeneratedByTopCat.adjCounit", "GeneratedByTopCat.adjUnitIso", "GeneratedByTopCat.fullyFaithfulToTopCat", "GeneratedByTopCat.of", "ContinuousGeneratedByCat.toTopCat", "ContinuousGeneratedByCat.fromGeneratedByTopCat", "ContinuousGeneratedByCat.equivalence", "ContinuousGeneratedByCat.adj", "ContinuousGeneratedByCat.homMk", "ContinuousGeneratedByCat.adjCounit", "ContinuousGeneratedByCat.adjUnitIso", "ContinuousGeneratedByCat.equivalenceCounitIso", "ContinuousGeneratedByCat.equivalenceUnitIso", "ContinuousGeneratedByCat.equivalenceFunctorIso", "ContinuousGeneratedByCat.fullyFaithfulToTopCat", "TopCat.toGeneratedByTopCat", "TopCat.toContinuousGeneratedByCat"}
# JB317: Faces and vertices of simplices, Generating arrows of a homotopy category.
READABLE |= {"SSet.Truncated.HomotopyCategory.homMk", "SSet.Truncated.mapHomotopyCategory", "SSet.Truncated.HomotopyCategory.quotientFunctor", "SSet.Truncated.HomotopyCategory.morphismPropertyHomMk", "SSet.Truncated.ev0₂", "SSet.Truncated.ev1₂", "SSet.Truncated.ev2₂", "SSet.Truncated.hoFunctor₂", "SSet.Truncated.ev01₂", "SSet.Truncated.ev02₂", "SSet.Truncated.ev12₂", "SSet.Truncated.δ0₂", "SSet.Truncated.δ1₂", "SSet.Truncated.δ2₂", "SSet.Truncated.ι0₂", "SSet.Truncated.ι1₂", "SSet.Truncated.ι2₂", "SSet.HomotopyCategory.mk", "SSet.HomotopyCategory.rec", "SSet.HomotopyCategory.homMk", "SSet.OneTruncation₂.map", "SSet.oneTruncation₂"}
# JB316: Quadratic forms and polarization, Quadratic forms in a basis.
READABLE |= {"QuadraticMap.restrict", "QuadraticMap.linMulLin", "QuadraticForm.toMatrix", "LinearMap.compQuadraticMap'", "QuadraticMap.basisRepr", "LinearEquiv.congrQuadraticMap", "QuadraticForm.discr", "LinearMap.compQuadraticMap", "Matrix.toQuadraticForm'", "QuadraticMap.associated'", "QuadraticMap.copy", "LinearMap.BilinMap.toQuadraticMapAddMonoidHom", "LinearMap.BilinMap.toQuadraticMapLinearMap", "QuadraticMap.evalAddMonoidHom", "QuadraticMap.ofPolar", "QuadraticMap.proj", "QuadraticMap.restrictScalars"}
# JB315: Extending a partial linear map, Composition of partial linear maps.
READABLE |= {"LinearPMap.inverse", "LinearPMap.domRestrict", "LinearPMap.supSpanSingleton", "LinearPMap.mkSpanSingleton", "LinearPMap.sSup", "LinearPMap.sup", "LinearPMap.mkSpanSingleton'", "LinearPMap.eqLocus", "LinearPMap.coprod", "LinearPMap.fst", "LinearPMap.snd", "LinearPMap.codRestrict", "LinearPMap.comp", "Submodule.toLinearPMap", "LinearMap.toPMap", "LinearMap.compPMap"}
# JB314: Time slices of path homotopies, Operations on path classes.
READABLE |= {"Path.Homotopic.Quotient.cast", "Path.Homotopic.Quotient.trans", "Path.Homotopic.Quotient.map", "Path.Homotopic.Quotient.refl", "Path.Homotopic.Quotient.symm", "Path.Homotopy.eval", "Path.Homotopy.symm", "Path.Homotopy.hcomp", "Path.Homotopy.trans", "Path.Homotopy.cast", "Path.Homotopy.map", "Path.Homotopy.refl", "Path.Homotopy.symm₂", "Path.Homotopy.pathCast", "Path.Homotopy.reparam"}
# JB313: Restricted product coordinates, Insertion and reindexing.
READABLE |= {"RestrictedProduct.inclusion", "RestrictedProduct.structureMap", "RestrictedProduct.mapAlong", "RestrictedProduct.mk", "RestrictedProduct.map", "RestrictedProduct.single", "RestrictedProduct.mulSingle", "RestrictedProduct.evalMonoidHom", "RestrictedProduct.evalRingHom", "RestrictedProduct.mapAlongAddMonoidHom", "RestrictedProduct.mapAlongMonoidHom", "RestrictedProduct.mapAlongRingHom", "RestrictedProduct.mulSingleMonoidHom", "RestrictedProduct.singleAddMonoidHom", "RestrictedProduct.coeAddMonoidHom", "RestrictedProduct.coeMonoidHom", "RestrictedProduct.evalAddMonoidHom"}
# JB312: Compact support bounds, Differentiation and pairing.
READABLE |= {"ContDiffMapSupportedIn.structureMapCLM", "ContDiffMapSupportedIn.structureMapLM", "ContDiffMapSupportedIn.fderivLM", "ContDiffMapSupportedIn.fderivCLM", "ContDiffMapSupportedIn.integralAgainstBilinCLM", "ContDiffMapSupportedIn.integralAgainstBilinLM", "ContDiffMapSupportedIn.iteratedFDerivLM", "ContDiffMapSupportedIn.monoLM", "ContDiffMapSupportedIn.monoCLM", "ContDiffMapSupportedIn.toBoundedContinuousFunctionLM", "ContDiffMapSupportedIn.copy", "ContDiffMapSupportedIn.of_support_subset", "ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM", "ContDiffMapSupportedIn.bilinLeftCLM", "ContDiffMapSupportedIn.Simps.coe", "ContDiffMapSupportedIn.mkCLM", "ContDiffMapSupportedIn.mkCLMtoNormedSpace", "ContDiffMapSupportedIn.postcompLM", "ContDiffMapSupportedIn.postcompCLM"}
# JB311: Lifting multilinear forms, Tensor products of maps.
READABLE |= {"PiTensorProduct.map", "PiTensorProduct.lift", "PiTensorProduct.reindex", "PiTensorProduct.tprodCoeff", "PiTensorProduct.lifts", "PiTensorProduct.Eqv", "PiTensorProduct.liftAux", "PiTensorProduct.piTensorHomMap", "PiTensorProduct.congr", "PiTensorProduct.piTensorHomMapFun₂", "PiTensorProduct.mapMonoidHom", "PiTensorProduct.mapMultilinear", "PiTensorProduct.map₂", "PiTensorProduct.piTensorHomMap₂", "PiTensorProduct.liftAddHom"}
# JB310: Multiplicative Lie group sections, Additive Lie group sections.
READABLE |= {"smoothSheafGroup", "smoothSheafCommGroup", "smoothPresheafGroup", "smoothPresheafCommGroup", "smoothSheafCommGroup.compLeft", "smoothSheafAddGroup", "smoothSheafAddCommGroup", "smoothPresheafAddGroup", "smoothPresheafAddCommGroup", "smoothSheafAddCommGroup.compLeft"}
# JB309: Smooth germs and sections, Pulling back smooth sections.
READABLE |= {"smoothSheaf", "smoothSheafCommRing", "smoothSheafCommRing.eval", "smoothSheafCommRing.forgetStalk", "smoothSheaf.eval", "smoothSheaf.evalHom", "smoothSheaf.evalAt", "smoothSheafCommRing.evalAt", "ContMDiff.smoothSheafHom", "ContMDiff.smoothSheafCommRingHom", "smoothSheafRing", "smoothPresheafRing", "smoothPresheafCommRing"}
# JB308: Coordinate maps of sequence spaces, Insertion at a single coordinate.
READABLE |= {"lp.single", "lp.linearMapOfLE", "lp.singleContinuousAddMonoidHom", "lp.singleContinuousLinearMap", "lp.toNorm", "lp.tsumCLM", "lp.zeroBasis", "lp.coeFnAddMonoidHom", "lp.evalₗ", "lp.lsingle", "lp.singleAddMonoidHom", "lpSubmodule", "lp.evalCLM", "lpInftySubalgebra", "lpInftySubring"}
# JB307: Coordinate projections in product norms, Isometries of products.
READABLE |= {"WithLp.fstₗ", "WithLp.sndₗ", "WithLp.fstL", "WithLp.sndL", "WithLp.prodContinuousLinearEquiv", "WithLp.homeomorphProd", "WithLp.uniformEquivProd", "WithLp.prodEquivₗᵢ", "WithLp.idemFst", "WithLp.idemSnd", "IsometryEquiv.withLpProdUnique", "IsometryEquiv.withLpUniqueProd", "IsometryEquiv.withLpProdComm", "IsometryEquiv.withLpProdAssoc", "IsometryEquiv.withLpProdCongr", "LinearIsometryEquiv.withLpProdUnique", "LinearIsometryEquiv.withLpUniqueProd", "LinearIsometryEquiv.withLpProdComm", "LinearIsometryEquiv.withLpProdAssoc", "LinearIsometryEquiv.withLpProdCongr", "LinearIsometry.withLpProdMap"}
# JB306: Ordinary homotopies of self maps, Constrained homotopies of self maps, Relative homotopies of self maps.
READABLE |= {"ContinuousMap.Homotopy.symm", "ContinuousMap.Homotopy.trans", "ContinuousMap.Homotopy.cast", "ContinuousMap.Homotopy.refl", "ContinuousMap.Homotopy.prodMk", "ContinuousMap.Homotopy.prodMap", "ContinuousMap.Homotopy.comp", "ContinuousMap.Homotopy.compContinuousMap", "ContinuousMap.HomotopyWith.symm", "ContinuousMap.HomotopyWith.trans", "ContinuousMap.HomotopyWith.cast", "ContinuousMap.HomotopyWith.refl", "ContinuousMap.HomotopyRel.symm", "ContinuousMap.HomotopyRel.trans", "ContinuousMap.HomotopyRel.cast", "ContinuousMap.HomotopyRel.refl", "ContinuousMap.HomotopyRel.compContinuousMap", "ContinuousMap.Homotopy.pi", "ContinuousMap.Homotopy.piMap"}
# JB305: Transport of bundle charts, Gluing real bundle charts.
READABLE |= {"Bundle.Trivialization.preimageHomeomorph", "Bundle.Trivialization.preimageSingletonHomeomorph", "Bundle.Trivialization.sourceHomeomorphBaseSetProd", "Bundle.Trivialization.compHomeomorph", "Bundle.Trivialization.homeomorphComp", "Bundle.Trivialization.transFiberHomeomorph", "Bundle.Trivialization.piecewiseLe", "Bundle.Trivialization.piecewiseLeOfEq", "Bundle.Trivialization.piecewise", "Bundle.Trivialization.disjointUnion"}
# JB304: Restriction and extension of chart domains, Lifting a curve in a chart.
READABLE |= {"Bundle.Trivialization.restrictPreimage", "Bundle.Trivialization.restrictPreimage'", "Bundle.Trivialization.codExtend", "Bundle.Trivialization.codExtend'", "Bundle.Trivialization.domExtend", "Bundle.Pretrivialization.restrictPreimage", "Bundle.Pretrivialization.restrictPreimage'", "Bundle.Pretrivialization.codExtend", "Bundle.Pretrivialization.codExtend'", "Bundle.Pretrivialization.domExtend", "Bundle.Trivialization.restrOpen", "Bundle.Trivialization.lift", "Bundle.Trivialization.liftCM", "Bundle.Trivialization.clift"}
# JB303: Transitions on a line bundle, Underlying pretrivializations.
READABLE |= {"Bundle.Trivialization.IsLinear", "Bundle.Trivialization.toPretrivialization", "Bundle.Trivialization.coordChange", "Bundle.Trivialization.coordChangeL", "Bundle.Trivialization.coordChangeHomeomorph", "Bundle.Trivialization.symmₗ", "Bundle.Trivialization.symm", "Bundle.Trivialization.symmL", "Bundle.Trivialization.linearMapAt", "Bundle.Trivialization.continuousLinearMapAt", "Bundle.Trivialization.linearEquivAt", "Bundle.Trivialization.continuousLinearEquivAt", "Bundle.Pretrivialization.IsLinear", "Bundle.Pretrivialization.symmₗ", "Bundle.Pretrivialization.symm", "Bundle.Pretrivialization.linearMapAt", "Bundle.Pretrivialization.linearEquivAt"}
# JB302: Multiplicative homeomorphisms, Additive homeomorphisms.
READABLE |= {"ContinuousMulEquiv.trans", "ContinuousMulEquiv.refl", "ContinuousMulEquiv.mk'", "ContinuousMulEquiv.toHomeomorph", "MulEquiv.toContinuousMulEquiv", "ContinuousMonoidHom.ofClass", "ContinuousMonoidHom.toContinuousMonoidHom", "ContinuousAddEquiv.trans", "ContinuousAddEquiv.refl", "ContinuousAddEquiv.mk'", "ContinuousAddEquiv.toHomeomorph", "AddEquiv.toContinuousAddEquiv", "ContinuousAddMonoidHom.ofClass", "ContinuousAddMonoidHom.toContinuousAddMonoidHom"}
# JB301: Multiplicative continuous endomorphisms, Additive continuous endomorphisms.
READABLE |= {"ContinuousMonoidHom.id", "ContinuousMonoidHom.prod", "ContinuousMonoidHom.prodMap", "ContinuousMonoidHom.swap", "ContinuousMonoidHom.diag", "ContinuousMonoidHom.inl", "ContinuousMonoidHom.inr", "ContinuousMonoidHom.fst", "ContinuousMonoidHom.snd", "ContinuousMonoidHom.coprod", "ContinuousMonoidHom.toContinuousMap", "ContinuousMonoidHom.mul", "ContinuousMonoidHom.inv", "ContinuousAddMonoidHom.id", "ContinuousAddMonoidHom.prod", "ContinuousAddMonoidHom.prodMap", "ContinuousAddMonoidHom.swap", "ContinuousAddMonoidHom.diag", "ContinuousAddMonoidHom.inl", "ContinuousAddMonoidHom.inr", "ContinuousAddMonoidHom.fst", "ContinuousAddMonoidHom.snd", "ContinuousAddMonoidHom.coprod", "ContinuousAddMonoidHom.toContinuousMap", "ContinuousAddMonoidHom.add", "ContinuousAddMonoidHom.neg"}
# JB300: Fiberwise linear charts, Values at points and endpoints.
READABLE |= {"Topology.RelCWComplex.map", "Topology.CWComplex.OneSkeletonGraph", "smoothSheafCommRing.evalHom", "FiberwiseLinear.openPartialHomeomorph", "contMDiffFiberwiseLinear"}
# JB299: Local presentations and chart changes, Derivatives and open images.
READABLE |= {"Manifold.IsImmersionOfComplement", "Manifold.IsLocalSourceTargetProperty", "Manifold.LiftSourceTargetPropertyAt", "OpenPartialHomeomorph.MDifferentiable", "ModelWithCorners.extendCoordChange", "mvfderivWithin", "ContMDiffInv₀", "IsLocalDiffeomorph.image"}
# JB298: Upper topologies and finite quotients, Lifting through open immersions, Change of coefficients and coproducts.
READABLE |= {"Alexandrov.principals", "Alexandrov.principalsKanExtension", "ProfiniteGrp.toFiniteQuotientFunctor", "AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.lift", "AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.lift", "CategoryTheory.NatTrans.onPresheaf", "AlgebraicGeometry.LocallyRingedSpace.coproduct"}
# JB297: Nested opens and compact sets, Lifting charts and acting on fibers.
READABLE |= {"TopologicalSpace.Opens.overEquivalence", "TopologicalSpace.Compacts.baseChangeOpenNhds", "TopologicalSpace.Opens.baseChangeCompactsInside", "OpenPartialHomeomorph.lift_openEmbedding", "IsQuotientCoveringMap.toPermFiber", "deck"}
# JB296: Picard bounds at the center, Constant speeds and parabolic actions.
READABLE |= {"IsPicardLindelof", "HasConstantSpeedOnWith", "Matrix.GeneralLinearGroup.parabolicFixedPoint"}
# JB295: Pairings and adjoints, Hilbert sums and compact operators.
READABLE |= {"IsHilbertSum", "Submodule.adjoint", "BoundedContinuousFunction.char", "compactOperator"}
# JB294: Lifts and completion of additive maps, Uniform extensions and separation.
READABLE |= {"NormedAddGroupHom.completion", "NormedAddGroupHom.Equalizer.liftEquiv", "SeparationQuotient.lift₂", "entourageProd", "UniformSpaceCat.extensionHom"}
# JB293: Powers of positive units, Restriction after transfer.
READABLE |= {"CFC.nnrpow", "CFC.conjSqrt", "Units.cfcRpow", "cfcHomTransfer", "cfcₙHomTransfer", "SpectrumRestricts.starAlgHom", "QuasispectrumRestricts.nonUnitalStarAlgHom"}
# JB292: Polynomial separation and pullback, Spectral coordinates and approximate units.
READABLE |= {"polynomialFunctions", "Homeomorph.compStarAlgEquiv'", "ContinuousMap.realToRCLikeStarAlgHom", "StarAlgebra.elemental", "continuousFunctionalCalculus", "Filter.IsIncreasingApproximateUnit", "CStarAlgebra.approximateUnit"}
# JB291: Coordinate columns and alternating forms, Bounds from seminorms and bases.
READABLE |= {"Seminorm.IsBounded", "ContinuousLinearEquiv.piRing", "AlternatingMap.mkContinuous", "Module.Basis.norm"}
# JB290: Tensor evaluation of second derivatives, Local inverses and gradients.
READABLE |= {"HasGradientAtFilter", "HasStrictFDerivAt.localInverse", "ContDiffPointwiseHolderAt", "tensorIteratedFDerivTwo", "tensorIteratedFDerivWithinTwo"}
# JB289: Coordinates of box faces, Refining complementary boxes.
READABLE |= {"BoxIntegral.Box.face", "BoxIntegral.Prepartition.toSubordinate", "BoxIntegral.IntegrationParams.toFilteriUnion", "BoxIntegral.TaggedPrepartition.unionComplToSubordinate"}
# JB288: Nearby units, Restriction and conjugation, Cauchy bounds for roots.
READABLE |= {"Units.add", "Units.oneSub", "Units.ofNearby", "Polynomial.cauchyBound", "AbsoluteValue.under", "RCLike.conjAe", "unitSphereToUnits"}
# JB287: Directed displacement, Convex combinations inside an interval.
READABLE |= {"signedDist", "AffineSpace.asymptoticNhds", "Set.Icc.convexComb", "thickenedIndicator"}
# JB286: Hypergeometric expansion of the exponential, Mean iteration and angle signs.
READABLE |= {"Real.Angle.sign", "NNReal.agmSequences", "Complex.IsExpCmpFilter", "Complex.regularizedHGFun", "Complex.regularizedHGFunCoeff"}
# JB285: Passage to the model fiber, Linear and alternating maps in local coordinates.
READABLE |= {"ContinuousLinearMap.inCoordinates", "ContinuousAlternatingMap.inCoordinates", "VectorBundle.continuousLinearEquivAt", "FiberBundle.homeomorphAt"}
# JB284: Bases of adic neighborhoods, The adic nilradical.
READABLE |= {"IsAdic", "topologicalNilradical", "SubmodulesBasis", "SubmodulesRingBasis"}
# JB283: Hulls and kernels, Generic points of components.
READABLE |= {"PrimitiveSpectrum.kernel", "PrimitiveSpectrum.hull", "genericPoints.ofComponent", "genericPoints.component"}
# JB282: Distances at a common stage, Continuous maps into disjoint unions.
READABLE |= {"Metric.Sigma.dist", "Metric.inductiveLimitDist", "ContinuousMap.sigmaCodHomeomorph", "Homeomorph.sigmaProdDistrib"}
# JB281: Outer approximations and doubling, Rectangles and independent edges.
READABLE |= {"IsClosed.apprSeq", "IsUnifLocDoublingMeasure.doublingConstant", "SimpleGraph.binomialRandom", "MeasureTheory.OuterMeasure.pi"}
# JB280: Volume in orthonormal coordinates, Radial and spherical measures.
READABLE |= {"MeasureTheory.Measure.toSphere", "Module.Basis.addHaar", "AlternatingMap.measure", "MeasureTheory.Measure.volumeIoiPow", "OrthonormalBasis.measurableEquiv"}
# JB279: Stabilizers up to null sets, Haar measure under dilation.
READABLE |= {"MulAction.aestabilizer", "AddAction.aestabilizer", "MeasureTheory.distribHaarChar"}
# JB278: Discrete filtrations, Counting upcrossings.
READABLE |= {"MeasureTheory.IsStronglyPredictable", "MeasureTheory.Filtration.limitProcess", "MeasureTheory.upcrossings"}
# JB277: Tightness and continuous transformations, Subgaussian kernel bounds.
READABLE |= {"MeasureTheory.IsTightMeasureSet", "MeasureTheory.TendstoInDistribution", "ProbabilityTheory.Kernel.HasSubgaussianMGF"}
# JB276: Recovering a history from its segments, A threshold marginal.
READABLE |= {"IicProdIoc", "MeasurableEquiv.piCurry", "MeasureTheory.Measure.IicSnd"}
# JB275: Densities and products of vector measures, Weighting a scalar.
READABLE |= {"MeasureTheory.VectorMeasure.withDensity", "MeasureTheory.VectorMeasure.trim", "MeasureTheory.VectorMeasure.HasProd", "MeasureTheory.weightedSMul"}
# JB274: Bases from a splitting and an additive subgroup, Multiplication and free products.
READABLE |= {"Module.Basis.ofSplitExact", "Module.Basis.addSubgroupOfClosure", "Submodule.LinearDisjoint.mulMap", "LinearAlgebra.FreeProduct.rel'"}
# JB273: Two matrix actions, Extracting vectors and including points.
READABLE |= {"Matrix.SpecialLinearGroup.lineStab", "Matrix.UnitaryGroup.toLin'", "equiv_linearIndependent", "AffineSubspace.subtype"}
# JB272: Smith coordinates for quotient classes, A principal ideal and a second ideal.
READABLE |= {"Submodule.IsPrincipal.generator", "LinearMap.subToSupQuotient", "Ideal.quotientEquivDirectSum", "Submodule.quotientEquivDirectSum"}
# JB271: Duality of coordinate spaces, Duals after scalar extension.
READABLE |= {"Module.Dual.baseChange", "coevaluation", "LinearMap.BilinForm.toDual", "dotProductEquiv", "IsBaseChange.toDualBaseChange", "TensorProduct.AlgebraTensorModule.dualDistrib"}
# JB270: Multilinear maps on direct sums, Multilinear coordinates.
READABLE |= {"MultilinearMap.fromDirectSumEquiv", "MultilinearMap.freeFinsuppEquiv", "Pi.basis", "Basis.multilinearMap"}
# JB269: Currying continuous multilinear forms, Substitution into multilinear forms.
READABLE |= {"MultilinearMap.compMultilinearMap", "multilinearCurryRightEquiv", "continuousMultilinearCurryRightEquiv'", "ContinuousMultilinearMap.alternatization"}
# JB268: Extending independent families, Rescaling a basis.
READABLE |= {"Module.Basis.sumQuot", "Module.Basis.sumExtend", "Module.Basis.toMatrixEquiv", "Module.Basis.groupSMul"}
# JB267: Two sided ideals and congruences of matrices, Products and complements of modules.
READABLE |= {"RingCon.matrix", "TwoSidedIdeal.matrix", "Submodule.goursatFst", "Submodule.goursatSnd", "LinearMap.kerComplementEquivRange", "LinearEquiv.skewProd"}
# JB266: Algebra presentations and scalar extension, Quadratic forms on products.
READABLE |= {"IsSymmetricAlgebra", "IsSymmetricAlgebra.lift", "CliffordAlgebra.toBaseChange", "CliffordAlgebra.ofBaseChange", "QuadraticMap.pi"}
# JB265: Alternating products, Graded tensor multiplication.
READABLE |= {"AlternatingMap.domCoprod", "AlternatingMap.domCoprod'", "TensorProduct.gradedComm", "TensorProduct.gradedMul"}
# JB264: Coordinates of exterior basis vectors, Graded tensor and exterior algebras.
READABLE |= {"exteriorPower.ιMulti_family", "ExteriorAlgebra.ιMulti_family", "exteriorPower.ιMultiDual", "ExteriorAlgebra.GradedAlgebra.ι", "TensorAlgebra.GradedAlgebra.ι", "TensorAlgebra.toDirectSum", "TensorAlgebra.ofDirectSum"}
# JB263: The canonical coroot form, Recognizing type $G_2$.
READABLE |= {"RootPairing.corootSpan", "RootPairing.coreflection", "RootPairing.CorootForm", "RootPairing.IsG2", "RootPairing.IsNotG2"}
# JB262: Coroots over a commutative ring, Reflections as involutions.
READABLE |= {"LinearMap.IsReflective", "LinearMap.IsReflective.coroot", "Module.reflection"}
# JB261: The valuation ring and its value group, Ultrametric field norms.
READABLE |= {"Valued.extensionValuation", "Valued.maximalIdeal", "WithVal.valueGroupEquiv", "NormedField.valuation"}
# JB260: Lifting from Stonean spaces, A compactified sequence.
READABLE |= {"CompHaus.lift", "Profinite.lift", "LightProfinite.natUnionInftyEmbedding"}
# JB259: Coordinate restrictions, Products of profinite groups.
READABLE |= {"Profinite.IndexFunctor.π_app", "Profinite.IndexFunctor.map", "Profinite.pi", "ProfiniteGrp.pi", "ProfiniteAddGrp.pi"}
# JB258: Recovering a function from its restriction, Extending to a discrete space.
READABLE |= {"Dense.extend", "BoundedContinuousFunction.extend", "IsDenseInducing.extendRingHom"}
# JB257: Topological direct sums, Extension from a dense subspace.
READABLE |= {"ContinuousLinearMap.projKerOfRightInverse", "ContinuousLinearMap.ofIsTopCompl", "ContinuousLinearMap.extend"}
# JB256: Topologies induced by bilinear forms, Evaluation of the continuous dual.
READABLE |= {"LinearMap.IsContPerfPair", "LinearMap.IsWeak", "topDualPairing"}
# JB255: Integrating over blocks of coordinates, Integrating over a random trajectory.
READABLE |= {"MeasureTheory.lmarginal", "ProbabilityTheory.Kernel.lmarginalPartialTraj"}
# JB254: Cylinder membership, Consistent finite products.
READABLE |= {"MeasureTheory.cylinder", "MeasureTheory.IsProjectiveMeasureFamily", "MeasureTheory.Measure.infinitePiNat"}
# JB253: Unitary operators as isometries, Representation of coercive forms.
READABLE |= {"Unitary.linearIsometryEquiv", "LinearIsometryEquiv.conjStarAlgEquiv", "IsCoercive.continuousLinearEquivOfBilin"}
# JB252: The argument of a unitary, Selfadjoint contractions.
READABLE |= {"selfAdjoint.expUnitary", "Unitary.argSelfAdjoint", "Unitary.openPartialHomeomorph", "selfAdjoint.unitarySelfAddISMul"}
# JB251: Functions on clopen sets, Positive and negative parts.
READABLE |= {"LocallyConstant.indicator", "LocallyConstant.mulIndicator", "LocallyConstant.charFn", "BoundedContinuousFunction.nnrealPart"}
# JB250: Minimum internal covers, Maximum packings.
READABLE |= {"Metric.IsCover", "Metric.minimalCover", "Metric.maximalSeparatedSet"}
# JB249: Coordinates after scalar extension, Tensor factors in two algebras.
READABLE |= {"Algebra.TensorProduct.equivPiOfFiniteBasis", "Algebra.TensorProduct.equivFinsuppOfBasis", "Algebra.TensorProduct.opAlgEquiv", "TensorProduct.AlgebraTensorModule.tensorTensorTensorComm"}
# JB248: Changing scalars in a tensor square, Tensor products of bilinear forms.
READABLE |= {"TensorProduct.mapOfCompatibleSMul", "TensorProduct.equivOfCompatibleSMul", "TensorProduct.lidOfCompatibleSMul", "TensorProduct.map₂"}
# JB247: The empty basis, Bijections between bases.
READABLE |= {"Basis.ofRankEqZero", "basisOfFinrankZero", "Module.Basis.empty", "Module.Basis.equiv'", "Module.Basis.indexEquiv"}
# JB246: The universal characteristic polynomial, Actions on columns.
READABLE |= {"Matrix.charpoly.univ", "Matrix.mvPolynomialX", "Matrix.toLinearEquiv", "Matrix.permMatrixHom"}
# JB245: Tensor entries of a Kronecker product, Matrix representations of endomorphisms.
READABLE |= {"Matrix.kroneckerTMulBilinear", "Matrix.kroneckerTMul", "Matrix.isRepresentation", "Matrix.Represents"}
# JB244: Homotopies with constraints, Lifting a homotopy through a covering.
READABLE |= {"FundamentalGroupoid.fundamentalGroupoidFunctor", "ContinuousMap.Homotopy.extend", "ContinuousMap.HomotopicWith", "IsCoveringMap.liftHomotopy"}
# JB243: Transporting simplicial splittings, Comparison with the normalized Moore complex.
READABLE |= {"CategoryTheory.SimplicialObject.Splitting.ofIso", "AlgebraicTopology.DoldKan.N₁_iso_normalizedMooreComplex_comp_toKaroubi"}
# JB242: Higher faces and projections, Low degrees of a signed degeneracy homotopy.
READABLE |= {"AlgebraicTopology.DoldKan.HigherFacesVanish", "AlgebraicTopology.DoldKan.hσ'", "AlgebraicTopology.DoldKan.P"}
# JB241: Skeleton and coskeleton, Coskeletal comparison.
READABLE |= {"CategoryTheory.SimplicialObject.sk", "CategoryTheory.SimplicialObject.cosk", "CategoryTheory.SimplicialObject.isoCoskOfIsCoskeletal"}
# JB240: Realization of a standard simplex, Barycentric coordinates and naturality.
READABLE |= {"SimplexCategory.toTop₀", "SimplexCategory.toTopHomeo"}
# JB239: The walking isomorphism, Edges and connected components.
READABLE |= {"SSet.coherentIso.hom", "SSet.coherentIso.inv", "SSet.hoFunctor", "SSet.Edge.toSubcomplex", "SSet.π₀.lift"}
# JB238: Transport of simplices, Simplicial colimits.
READABLE |= {"SSet.S.equivOfIso", "SSet.N.orderIsoOfIso", "SSet.orderEmbeddingN", "SSet.coconeN", "SSet.isColimitCoconeN", "SSet.coconeN'", "SSet.isColimitCoconeN'"}
# JB237: Assembly of conditional kernels, Conditional distributions of random variables.
READABLE |= {"ProbabilityTheory.Kernel.IsCondKernel", "ProbabilityTheory.Kernel.condKernelCountable", "ProbabilityTheory.HasCondDistrib", "ProbabilityTheory.condDistrib"}
# JB236: Partition densities of kernels, Disintegration on rectangles.
READABLE |= {"ProbabilityTheory.Kernel.densityProcess", "ProbabilityTheory.Kernel.density", "ProbabilityTheory.countableFiltration"}
# JB235: Exterior differentiation within a set, The alternating formula.
READABLE |= {"extDerivWithin", "extDeriv"}
# JB234: Pointwise derivative bounds, Cumulative derivative seminorms.
READABLE |= {"ContDiffMapSupportedIn.seminorm", "ContDiffMapSupportedIn.supSeminorm"}
# JB233: Composition of formal Taylor data, Vanishing after formal differentiation.
READABLE |= {"FormalMultilinearSeries.iteratedFDerivSeries", "FormalMultilinearSeries.taylorComp", "FormalMultilinearSeries.compAlongOrderedFinpartition"}
# JB232: Coordinates in an independent span, Prescribing values on a finite basis.
READABLE |= {"Module.Basis.constr", "Module.Basis.constrL", "LinearIndependent.repr", "LinearIndependent.linearCombinationEquiv"}
# JB231: Symmetry of the projective cross product, Orthogonality of the projective cross product.
READABLE |= {"Projectivization.cross", "Projectivization.orthogonal"}
# JB230: The tensor functional of the inner product, The canonical element of the tensor square.
READABLE |= {"InnerProductSpace.canonicalContravariantTensor", "InnerProductSpace.canonicalCovariantTensor"}
# JB229: Units acting on the right, Transport of multilinear maps.
READABLE |= {"ContinuousLinearEquiv.unitsEquivAut", "ContinuousLinearEquiv.toLinearEquivMonoidHom", "ContinuousLinearEquiv.continuousMultilinearMapCongrLeft", "ContinuousLinearEquiv.continuousMultilinearMapCongrRight"}
# JB228: Interpolation at two points, Uniform approximation.
READABLE |= {"Subalgebra.SeparatesPoints", "Set.SeparatesPointsStrongly"}
# JB227: Weak betweenness, Strict betweenness.
READABLE |= {"List.Wbtw", "List.Sbtw"}
# JB226: Symplectic matrices, The standard symplectic form.
READABLE |= {"Matrix.symplecticGroup", "SymplecticGroup.symJ", "Matrix.J"}
# JB225: Transvections on left modules, Dilatransvections on left modules.
READABLE |= {"LinearEquiv.transvection", "LinearEquiv.dilatransvection"}
# JB224: Polars of subspaces, Polars in the continuous dual.
READABLE |= {"LinearMap.polar", "LinearMap.polarSubmodule", "StrongDual.polarSubmodule"}
# JB223: Inverse series, Order of a nonzero series.
READABLE |= {"FormalMultilinearSeries.leftInv", "FormalMultilinearSeries.rightInv", "FormalMultilinearSeries.order"}
# JB222: Finite cyclic Fourier transforms, Cyclic phases and roots of unity.
READABLE |= {"ZMod.dft", "ZMod.rootsOfUnityAddChar", "rootsOfUnitytoCircle", "rootsOfUnityCircleEquiv"}
# JB221: Currying continuous alternating forms, Alternating uncurrying.
READABLE |= {"AlternatingMap.curryLeft", "ContinuousAlternatingMap.curryLeft", "ContinuousAlternatingMap.alternatizeUncurryFin", "AlternatingMap.alternatizeUncurryFin", "ContinuousAlternatingMap.alternatizeUncurryFinCLM"}
# JB220: Algebraic dual extension, Extension on the weak dual.
READABLE |= {"Module.Dual.extendRCLikeₗ", "WeakDual.extendRCLikeL", "Module.Dual.extendRCLike"}
# JB219: Multiplicative discrete convolution, Additive discrete convolution.
READABLE |= {"DiscreteConvolution.convolution", "DiscreteConvolution.ConvolutionExistsAt", "DiscreteConvolution.addConvolution", "DiscreteConvolution.AddConvolutionExistsAt"}
# JB218: Distance scaling, Ratio homomorphisms.
READABLE |= {"Dilation.ratio", "DilationEquiv.ratioHom"}
# JB217: Vanishing outside a set, Closure of a function ideal.
READABLE |= {"ContinuousMap.idealOfSet", "ContinuousMap.setOfIdeal"}
# JB216: Positive parts of compactly supported functions, Nonnegative integration functionals.
READABLE |= {"CompactlySupportedContinuousMap.integralLinearMap", "CompactlySupportedContinuousMap.nnrealPart", "CompactlySupportedContinuousMap.toReal", "ContinuousMap.realToNNReal"}
# JB215: Centered covariance, Uncentered second moments.
READABLE |= {"ProbabilityTheory.covarianceBilin", "ProbabilityTheory.covarianceOperator"}
# JB214: Measurability for a smaller sigma algebra, Norms after restriction of a measure.
READABLE |= {"MeasureTheory.lpMeas", "MeasureTheory.lpMeasSubgroup", "MeasureTheory.lpMeasSubgroupToLpTrim"}
# JB213: Kolmogorov increment bounds, Kolmogorov modifications.
READABLE |= {"ProbabilityTheory.IsKolmogorovProcess", "ProbabilityTheory.IsAEKolmogorovProcess", "ProbabilityTheory.IsAEKolmogorovProcess.mk"}
# JB212: Joint independence of events under a kernel, Two events under a Markov kernel.
READABLE |= {"ProbabilityTheory.Kernel.IndepSet", "ProbabilityTheory.Kernel.iIndepSet"}
# JB211: Multiplicative Haar translations, Additive Haar translations.
READABLE |= {"MeasureTheory.Measure.modularCharacterFun", "MeasureTheory.Measure.haarScalarFactor", "MeasureTheory.Measure.addModularCharacterFun", "MeasureTheory.Measure.addHaarScalarFactor"}
# JB210: Matrix coefficients of a form, Restriction and reversal of bilinear forms.
READABLE |= {"Matrix.toBilin'", "LinearMap.BilinForm.toMatrix'", "LinearMap.BilinForm.restrict", "LinearMap.BilinForm.flipHom", "LinearMap.lflip"}
# JB209: Parity sums in a determinant, Parity parts of an adjugate.
READABLE |= {"Matrix.detp", "Matrix.adjp"}
# JB208: Spectral columns of Hermitian matrices, Symmetric endomorphisms.
READABLE |= {"Matrix.IsHermitian.eigenvectorUnitary", "Matrix.IsHermitian.eigenvectorBasis", "LinearMap.IsSymmetric.eigenvectorBasis"}
# JB207: Alternating coface sums, Morphisms of coface complexes.
READABLE |= {"AlgebraicTopology.AlternatingCofaceMapComplex.obj", "AlgebraicTopology.alternatingCofaceMapComplex", "AlgebraicTopology.AlternatingCofaceMapComplex.map", "AlgebraicTopology.AlternatingCofaceMapComplex.objD"}
# JB206: Dimension of an ordinal sum, Vertex inclusions in an ordinal sum.
READABLE |= {"AugmentedSimplexCategory.tensorObjOf", "AugmentedSimplexCategory.inl'", "AugmentedSimplexCategory.inr'"}
# JB205: Pullbacks of pointed functions, Postcomposition of pointed functions.
READABLE |= {"ContinuousMapZero.starAlgEquivPrecomp", "ContinuousMapZero.nonUnitalStarAlgHom_postcomp", "ContinuousMapZero.nonUnitalStarAlgHom_precomp"}
# JB204: Selected orthonormal vectors, Euclidean coordinates.
READABLE |= {"OrthonormalBasis.span", "OrthonormalBasis.fromOrthogonalSpanSingleton", "OrthonormalBasis.singleton", "Pi.orthonormalBasis", "EuclideanSpace.proj"}
# JB203: Coefficients of a finitely supported family, Bases of direct sums.
READABLE |= {"Finsupp.basis", "DFinsupp.basis", "Finsupp.sigmaFinsuppLEquivPiFinsupp"}
# JB202: Transporting support, Finitely supported sequences.
READABLE |= {"Finsupp.submodule", "Finsupp.supportedEquivFinsupp", "Finsupp.congr", "LinearMap.prodOfFinsuppNat"}
# JB201: Endomorphisms acting coordinatewise, Singletons and zero rings.
READABLE |= {"Module.End.ringHomEndFinsupp", "Module.End.ringEquivEndFinsupp", "Finsupp.uniqueLinearEquiv", "Module.subsingletonEquiv"}
# JB200: Inclusions of summands, Reindexing summands.
READABLE |= {"DFinsupp.coprodMap", "iSupIndep.linearEquiv", "DFinsupp.domLCongr"}
# JB199: Multilinear derivative components, Finite power series of multilinear maps.
READABLE |= {"MultilinearMap.iteratedFDerivComponent", "ContinuousMultilinearMap.iteratedFDerivComponent", "ContinuousMultilinearMap.toFormalMultilinearSeries", "ContinuousLinearMap.toFormalMultilinearSeriesOfMultilinear"}
# JB198: Multilinear maps on scalar tuples, Restriction of complex forms.
READABLE |= {"ContinuousMultilinearMap.piFieldEquiv", "MultilinearMap.piRingEquiv", "ContinuousMultilinearMap.restrictScalars", "ContinuousMultilinearMap.restrictScalarsₗᵢ"}
# JB197: Products of continuous linear maps, Operators from the scalar line.
READABLE |= {"ContinuousLinearMap.prodₗ", "ContinuousLinearMap.prodL", "ContinuousLinearMap.prodₗᵢ", "ContinuousLinearMap.toSpanSingletonLE", "ContinuousLinearMap.toSpanSingletonCLE", "ContinuousLinearMap.toSpanSingletonLIE"}
# JB196: Reversing continuous bilinear forms, Sesquilinear reversal and evaluation.
READABLE |= {"ContinuousLinearMap.flipₗᵢ", "ContinuousLinearMap.flipₗᵢ'", "ContinuousLinearMap.apply'"}
# JB195: Spanning families of full size, Indexing by the spanning set.
READABLE |= {"basisOfTopLeSpanOfCardEqFinrank", "finsetBasisOfTopLeSpanOfCardEqFinrank", "setBasisOfTopLeSpanOfCardEqFinrank"}
# JB194: Submodules of adjoint endomorphisms, Bilinear orthogonality.
READABLE |= {"Submodule.orthogonalBilin", "LinearMap.isPairSelfAdjointSubmodule", "LinearMap.selfAdjointSubmodule", "LinearMap.skewAdjointSubmodule"}
# JB193: Affine combinations of connections, Checking a connection on a cover.
READABLE |= {"IsCovariantDerivativeOn", "ContMDiffVectorBundle", "CovariantDerivative.affineCombination", "CovariantDerivative.finiteAffineCombination", "CovariantDerivative.ofIsCovariantDerivativeOnOfOpenCover"}
# JB192: Coefficients of a local frame, Tensorial operations on sections.
READABLE |= {"IsLocalFrameOn", "IsLocalFrameOn.coeff", "IsLocalFrameOn.toBasisAt", "TensorialAt", "TensorialAt.mkHom", "TensorialAt.mkHom₂"}
# JB191: Dominated set functions, Extension to integrable functions.
READABLE |= {"MeasureTheory.DominatedFinMeasAdditive", "MeasureTheory.FinMeasAdditive", "MeasureTheory.setToFun"}
# JB190: Expansions in one tensor factor, Complexifying a basis.
READABLE |= {"TensorProduct.equivFinsuppOfBasisLeft", "TensorProduct.equivFinsuppOfBasisRight", "Module.Basis.baseChange"}
# JB189: Extending the span, Flat epimorphisms and spans.
READABLE |= {"Submodule.tensorToSpan", "Submodule.tensorEquivSpan", "Submodule.tensorSpanEquivSpan"}
# JB188: Characters of finite abelian groups, Finite character duality.
READABLE |= {"AddChar.complexBasis", "AddChar.doubleDualEquiv", "AddChar.circleEquivComplex"}
# JB187: Edges in the nerve, The nerve of an order.
READABLE |= {"CategoryTheory.nerve", "CategoryTheory.nerveMap", "CategoryTheory.nerveEquiv", "CategoryTheory.nerveFunctor", "CategoryTheory.nerve.homEquiv", "CategoryTheory.nerve.edgeMk", "PartOrd.nerveFunctor"}
# JB186: Singular simplices and continuous maps, Realization of representables.
READABLE |= {"TopCat.toSSetObjEquiv", "SSet.toTopSimplex", "SSet.stdSimplexToTop", "TopCat.toSSet", "SSet.toTop", "sSetTopAdj"}
# JB185: Corresponding orthonormal bases, Orthonormality and dimension.
READABLE |= {"Orthonormal.equiv", "LinearEquiv.isometryOfOrthonormal", "basisOfOrthonormalOfCardEqFinrank"}
# JB184: Tensor distribution over one direct sum, Tensor distribution over two direct sums.
READABLE |= {"TensorProduct.directSum", "TensorProduct.directSumLeft", "TensorProduct.directSumRight"}
# JB183: Coordinates of real quadratic forms, Tensor isometries of quadratic forms.
READABLE |= {"QuadraticForm.tmul", "QuadraticForm.baseChange", "QuadraticForm.toMatrix'", "QuadraticForm.discr'", "QuadraticForm.tensorAssoc", "QuadraticForm.tensorLId", "QuadraticForm.tensorRId"}
# JB182: Pairings of pure tensors, Extension of bilinear forms.
READABLE |= {"LinearMap.BilinForm.tensorDistrib", "LinearMap.BilinForm.tensorDistribEquiv", "LinearMap.BilinForm.baseChange"}
# JB181: Integral duals and the transpose, Values of the integral pairing.
READABLE |= {"LinearMap.BilinForm.dualSubmodule", "LinearMap.BilinForm.dualSubmoduleParing", "LinearMap.BilinForm.dualSubmoduleToDual"}
# JB180: Change of coefficients in the general linear group, Determinant subgroups.
READABLE |= {"Matrix.GeneralLinearGroup.map", "Matrix.GLPos", "Matrix.SpecialLinearGroup.toGLKerEquiv"}
# JB179: Images of open sets, Equivalences on open sets.
READABLE |= {"Topology.IsOpenEmbedding.functor", "IsOpenMap.functor", "TopologicalSpace.Opens.mapMapIso"}
# JB178: Fourier modes, Square integrable periodic signals.
READABLE |= {"fourierBasis", "fourierLp", "fourierSubalgebra"}
# JB177: Refining a prepartition, Empty boxes and uncovered regions.
READABLE |= {"BoxIntegral.Prepartition.biUnion", "BoxIntegral.Prepartition.biUnionIndex", "BoxIntegral.Prepartition.ofWithBot", "BoxIntegral.Prepartition.compl"}
# JB176: A zero convolution factor, Bilinear convolution on the line.
READABLE |= {"MeasureTheory.convolution", "MeasureTheory.ConvolutionExistsAt", "MeasureTheory.ConvolutionExists"}
# JB175: Fine Vitali selections, Differentiation of Borel measures.
READABLE |= {"VitaliFamily.FineSubfamilyOn", "VitaliFamily.filterAt", "VitaliFamily.limRatio", "VitaliFamily.limRatioMeas"}
# JB174: Taylor coefficients within a set, Derivatives of curves along filters.
READABLE |= {"iteratedFDerivWithin", "ftaylorSeriesWithin", "HasFTaylorSeriesUpToOn", "HasFDerivAtFilter", "HasDerivAtFilter"}
# JB173: Gauge estimates, Norm and gauge criteria.
READABLE |= {"Asymptotics.IsBigOTVS", "Asymptotics.IsLittleOTVS", "Asymptotics.IsThetaTVS"}
# JB172: Interpolation and dilation, Continuous affine maps.
READABLE |= {"AffineMap.lineMap", "AffineMap.homothety", "AffineMap.toConstProdLinearMap", "ContinuousAffineMap.lineMap", "ContinuousAffineMap.contLinear"}
# JB171: Angles on the unit circle, The probability character and centered arcs.
READABLE |= {"Circle.exp", "Circle.argPartialEquiv", "Circle.toUnits", "Circle.centeredArc", "Real.probChar"}
# JB170: Products of simplicial subcomplexes, The simplicial union product.
READABLE |= {"SSet.Subcomplex.prodIso", "SSet.Subcomplex.unionProd.ι₁", "SSet.Subcomplex.unionProd.ι₂", "SSet.Subcomplex.unionProd.ιIso"}
# JB169: Simplicial images and preimages, Generating a simplicial subset.
READABLE |= {"SSet.Subcomplex.toOfSimplex", "SSet.Subcomplex.evaluation", "SSet.Subcomplex.pair", "SSet.Subcomplex.toPairFunctor", "SSet.Subcomplex.toImage", "SSet.Subcomplex.fromPreimage"}
# JB168: Finite families in a common power norm, Consequences of convergence in power norm.
READABLE |= {"MeasureTheory.UniformIntegrable", "MeasureTheory.UnifIntegrable", "MeasureTheory.UnifTight"}
# JB167: Invariant measures from detailed balance, Irreducibility and proper kernels.
READABLE |= {"ProbabilityTheory.Kernel.IsReversible", "ProbabilityTheory.Kernel.Invariant", "ProbabilityTheory.Kernel.IsProper", "ProbabilityTheory.Kernel.IsIrreducible"}
# JB166: Finite dimensional Brownian laws, Processes with Brownian finite dimensional laws.
READABLE |= {"ProbabilityTheory.BrownianReal.projectiveFamily", "ProbabilityTheory.BrownianReal.covMatrix", "ProbabilityTheory.IsPreBrownianReal"}
# JB165: Bayes risk and minimax risk, Posterior minimization.
READABLE |= {"ProbabilityTheory.avgRisk", "ProbabilityTheory.bayesRisk", "ProbabilityTheory.minimaxRisk", "ProbabilityTheory.riskIncrease", "ProbabilityTheory.IsBayesEstimator", "ProbabilityTheory.IsArgminEstimator", "ProbabilityTheory.posterior"}
# JB164: Smooth operations in multiplicative notation, Smooth operations in additive notation.
READABLE |= {"ContMDiffSMul", "ContMDiffConstSMul", "ContMDiffVAdd", "ContMDiffConstVAdd"}
# JB163: Extending from the positive cone, Extending functions vanishing at a point.
READABLE |= {"ContinuousMap.toNNReal", "ContinuousMapZero.toNNReal", "StarAlgHom.realContinuousMapOfNNReal", "NonUnitalStarAlgHom.realContinuousMapZeroOfNNReal"}
# JB162: Split simplicial normalization, Normalizing formal retracts.
READABLE |= {"AlgebraicTopology.DoldKan.Γ₀.splitting", "AlgebraicTopology.DoldKan.Γ₀'", "AlgebraicTopology.DoldKan.Γ₂", "AlgebraicTopology.DoldKan.N₁", "AlgebraicTopology.DoldKan.N₂", "AlgebraicTopology.DoldKan.toKaroubiCompN₂IsoN₁", "CategoryTheory.SimplicialObject.Splitting.toKaroubiNondegComplexIsoN₁", "CategoryTheory.SimplicialObject.Split.toKaroubiNondegComplexFunctorIsoN₁"}
# JB161: Reconstruction of chain complexes, Reconstruction in the Karoubi envelope.
READABLE |= {"AlgebraicTopology.DoldKan.Γ₀NondegComplexIso", "AlgebraicTopology.DoldKan.Γ₀'CompNondegComplexFunctor", "AlgebraicTopology.DoldKan.N₁Γ₀", "AlgebraicTopology.DoldKan.N₂Γ₂ToKaroubiIso", "AlgebraicTopology.DoldKan.N₂Γ₂"}
# JB160: Duality of left homotopies, Duality of right homotopies.
READABLE |= {"HomotopicalAlgebra.Precylinder.LeftHomotopy.op", "HomotopicalAlgebra.Precylinder.LeftHomotopy.unop", "HomotopicalAlgebra.PrepathObject.RightHomotopy.op", "HomotopicalAlgebra.PrepathObject.RightHomotopy.unop"}
# JB159: Functoriality of the Cech nerve, Functoriality of the Cech conerve.
READABLE |= {"CategoryTheory.Arrow.mapCechNerve", "CategoryTheory.Arrow.mapAugmentedCechNerve", "CategoryTheory.Arrow.mapCechConerve", "CategoryTheory.Arrow.mapAugmentedCechConerve"}
# JB158: Universal property of profinite completion, Additive profinite completion.
READABLE |= {"ProfiniteGrp.ProfiniteCompletion.lift", "ProfiniteGrp.ProfiniteCompletion.homEquiv", "ProfiniteGrp.ProfiniteCompletion.adjunction", "ProfiniteAddGrp.ProfiniteCompletion.eta", "ProfiniteAddGrp.ProfiniteCompletion.etaFn"}
# JB157: Schwartz functions and their derivatives, Tensor evaluation and the Laplacian.
READABLE |= {"LineDeriv.laplacianCLM", "LineDeriv.tensorLineDerivTwo", "LineDeriv.iteratedLineDerivOpCLM", "LineDeriv.bilinearLineDerivTwo"}
# JB156: Bounded rules on Schwartz functions, Pullbacks and multipliers on Schwartz functions.
READABLE |= {"SchwartzMap.mkLM", "SchwartzMap.mkCLM", "SchwartzMap.mkCLMtoNormedSpace", "SchwartzMap.compCLM", "SchwartzMap.compCLMOfAntilipschitz", "SchwartzMap.smulRightCLM"}
# JB155: Selecting one summand in each slot, Coefficient tables of multilinear maps.
READABLE |= {"MultilinearMap.dfinsuppFamily", "MultilinearMap.dfinsuppFamilyₗ", "MultilinearMap.fromDFinsuppEquiv", "MultilinearMap.freeDFinsuppEquiv"}
# JB154: Currying two blocks of arguments, Tensor products on separate slots.
READABLE |= {"MultilinearMap.currySum", "MultilinearMap.uncurrySum", "MultilinearMap.currySumEquiv", "MultilinearMap.domCoprod", "MultilinearMap.domCoprod'", "MultilinearMap.domCoprodDep", "MultilinearMap.domCoprodDep'"}
# JB153: Extensions along a dense range, Extending equivalences by density.
READABLE |= {"LinearMap.extendOfNorm", "LinearMap.extendOfIsometry", "LinearEquiv.extend", "LinearEquiv.extendOfIsometry"}
# JB152: Finite representations and shears, Weighted displacements in modules.
READABLE |= {"Finsupp.linearCombinationOn", "Span.repr", "Finsupp.addSingleEquiv", "Finsupp.bilinearCombination", "Finset.affineCombination", "Finset.weightedVSub", "Finset.weightedVSubOfPoint"}
# JB151: Adding a basis vector, Extending a basis inside a submodule.
READABLE |= {"Module.Basis.mkFinCons", "Module.Basis.mkFinConsOfLE", "Module.Basis.mkFinSnoc", "Module.Basis.mkFinSnocOfLE"}
# JB150: Matrix permutations and block maps, Endomorphisms in a basis.
READABLE |= {"Matrix.reindexAddEquiv", "Matrix.reindexLinearEquiv", "Matrix.reindexRingEquiv", "Matrix.reindexAlgEquiv", "endVecRingEquivMatrixEnd", "endVecAlgEquivMatrixEnd", "algEquivMatrix", "Matrix.toLinOfInv"}
# JB149: Unital continuous functional calculus, Nonunital continuous functional calculus.
READABLE |= {"cfcHom", "cfcL", "cfcHomSuperset", "cfcUnits", "cfcₙHom", "cfcₙL", "cfcₙHomSuperset", "cfcₙHom_of_cfcHom"}
# JB148: Linear maps into products, Dependent indices and finite tuples.
READABLE |= {"Submodule.pi", "LinearEquiv.linearMapPi", "LinearEquiv.piCurry", "LinearEquiv.piRing"}
# JB147: Self adjoint parts in a complex star module, Substitution for the imaginary unit.
READABLE |= {"realPart", "imaginaryPart", "Complex.basisOneI", "Complex.lift"}
# JB146: Rectangular arrays and bilinear pairings, Rectangular arrays and semilinearity.
READABLE |= {"Matrix.toLinearMap₂'", "LinearMap.toMatrix₂'", "Matrix.toLinearMapₛₗ₂'", "LinearMap.toMatrixₛₗ₂'"}
# JB145: Perfect pairings of modules, Transposition in a perfect pairing.
READABLE |= {"LinearMap.IsPerfPair", "LinearMap.toPerfPair", "LinearMap.IsPerfectCompl", "LinearEquiv.flip"}
# JB144: Lebesgue decomposition for kernels, Separating sections for finite kernels.
READABLE |= {"ProbabilityTheory.Kernel.rnDeriv", "ProbabilityTheory.Kernel.rnDerivAux", "ProbabilityTheory.Kernel.mutuallySingularSet", "ProbabilityTheory.Kernel.mutuallySingularSetSlice", "ProbabilityTheory.Kernel.singularPart"}
# JB143: Operations on fine tagged prepartitions, Tags on subdivisions.
READABLE |= {"BoxIntegral.TaggedPrepartition.IsSubordinate", "BoxIntegral.Prepartition.biUnionTagged", "BoxIntegral.TaggedPrepartition.disjUnion", "BoxIntegral.TaggedPrepartition.infPrepartition", "BoxIntegral.TaggedPrepartition.biUnionPrepartition"}
# JB142: Affine automorphisms and units, Transport of affine functionals and homotheties.
READABLE |= {"AffineEquiv.equivUnitsAffineMap", "AffineEquiv.homothetyUnitsMulHom", "AffineEquiv.congrLeft", "AffineEquiv.congrLeftₗ", "AffineEquiv.linearHom"}
# JB141: Reindexing the finite composition sum, Composition of formal series.
READABLE |= {"FormalMultilinearSeries.comp", "FormalMultilinearSeries.compPartialSumSource", "FormalMultilinearSeries.compChangeOfVariables", "FormalMultilinearSeries.compPartialSumTarget", "FormalMultilinearSeries.compPartialSumTargetSet"}
# JB140: Changing the center of a multilinear series, Selecting slots in translated coefficients.
READABLE |= {"FormalMultilinearSeries.changeOrigin", "FormalMultilinearSeries.derivSeries", "FormalMultilinearSeries.changeOriginSeries", "FormalMultilinearSeries.changeOriginSeriesTerm", "FormalMultilinearSeries.changeOriginIndexEquiv"}
# JB139: Types of invertible real plane matrices, Möbius transformations on the upper half plane.
READABLE |= {"Matrix.GeneralLinearGroup.IsParabolic", "Matrix.GeneralLinearGroup.IsHyperbolic", "Matrix.GeneralLinearGroup.IsElliptic", "Matrix.GeneralLinearGroup.upperRightHom", "Matrix.GeneralLinearGroup.fixpointPolynomial", "UpperHalfPlane.J", "UpperHalfPlane.num", "UpperHalfPlane.denom", "UpperHalfPlane.smulAux'"}
# JB138: Generators of the Geck Lie algebra, The defining Geck representation.
READABLE |= {"RootPairing.GeckConstruction.lieAlgebra", "RootPairing.GeckConstruction.h", "RootPairing.GeckConstruction.e", "RootPairing.GeckConstruction.f", "RootPairing.GeckConstruction.cartanSubalgebra'", "RootPairing.GeckConstruction.u", "RootPairing.GeckConstruction.ωConjLieSubmodule", "RootPairing.GeckConstruction.h'"}
# JB137: Disintegration of finite joint kernels, Decoding Markov kernels.
READABLE |= {"ProbabilityTheory.Kernel.condKernel", "ProbabilityTheory.Kernel.condKernelReal", "ProbabilityTheory.Kernel.condKernelBorel", "ProbabilityTheory.Kernel.borelMarkovFromReal"}
# JB136: Trajectory laws, Finite projections of trajectories.
READABLE |= {"ProbabilityTheory.Kernel.traj", "ProbabilityTheory.Kernel.trajFun", "ProbabilityTheory.Kernel.trajMeasure", "MeasureTheory.inducedFamily"}
# JB135: Riesz content on compact sets, Prevariation on measurable sets.
READABLE |= {"NNRealRMK.rieszMeasure", "rieszContentAux", "rieszContent", "MeasureTheory.preVariationFun", "MeasureTheory.IsSigmaSubadditiveSetFun", "MeasureTheory.preVariation", "MeasureTheory.ennrealPreVariation"}
# JB134: Covolume for multiplicative actions, Covolume for additive actions.
READABLE |= {"MeasureTheory.QuotientMeasureEqMeasurePreimage", "MeasureTheory.covolume", "MeasureTheory.AddQuotientMeasureEqMeasurePreimage", "MeasureTheory.addCovolume"}
# JB133: Følner filters for multiplicative actions, Følner filters for additive actions.
READABLE |= {"IsFoelner", "maxFoelner", "IsAddFoelner", "maxAddFoelner"}
# JB132: Maps from disjoint unions, Continuous maps from quotient spaces.
READABLE |= {"ContinuousMap.sigmaMk", "ContinuousMap.sigmaEquiv", "ContinuousMap.sigma", "Topology.IsQuotientMap.lift", "Topology.IsQuotientMap.liftEquiv"}
# JB131: Countably branching schemes, Partial maps on branches.
READABLE |= {"CantorScheme.inducedMap", "CantorScheme.ClosureAntitone", "CantorScheme.VanishingDiam", "CantorScheme.Antitone", "CantorScheme.Disjoint"}
# JB130: Localizing sequences in discrete time, Stability under stopping.
READABLE |= {"ProbabilityTheory.Locally", "ProbabilityTheory.IsPreLocalizingSequence", "ProbabilityTheory.IsLocalizingSequence", "ProbabilityTheory.IsStable", "ProbabilityTheory.Locally.localSeq"}
# JB129: Substitution into bilinear forms, Products of linear functionals.
READABLE |= {"LinearMap.BilinForm.comp", "LinearMap.BilinForm.compLeft", "LinearMap.BilinForm.compRight", "LinearMap.BilinForm.congr", "LinearMap.BilinForm.linMulLin"}
# JB128: Orthonormal bases of orthogonal sums, Orthonormal frames in the plane.
READABLE |= {"DirectSum.IsInternal.collectedOrthonormalBasis", "DirectSum.IsInternal.sigmaOrthonormalBasisIndexEquiv", "DirectSum.IsInternal.subordinateOrthonormalBasis", "Complex.orthonormalBasisOneI", "Complex.isometryOfOrthonormal", "OrthonormalBasis.map"}
# JB127: Special linear matrices, Centers of special linear groups, Integral modular transformations.
READABLE |= {"Matrix.SpecialLinearGroup.map", "Matrix.SpecialLinearGroup.toLin'", "Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity", "Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity'", "Matrix.SpecialLinearGroup.coeMonoidHom", "ModularGroup.S", "ModularGroup.T"}
# JB126: Tensor products of subspaces, Tensor products of subalgebras.
READABLE |= {"Submodule.mulMap", "Submodule.mulMap'", "Submodule.lTensorOne", "Submodule.rTensorOne", "Submodule.lTensorOne'", "Submodule.rTensorOne'", "Subalgebra.mulMap", "Subalgebra.mulMap'", "Subalgebra.lTensorBot", "Subalgebra.rTensorBot", "Algebra.TensorProduct.algEquivIncludeRange", "Algebra.TensorProduct.linearEquivIncludeRange"}
# JB125: Bases from independent tuples, Independent sets and linear embeddings.
READABLE |= {"basisOfLinearIndependentOfCardEqFinrank'", "basisOfLinearIndependentOfCardEqFinrank", "basisOfPiSpaceOfLinearIndependent", "finsetBasisOfLinearIndependentOfCardEqFinrank", "setBasisOfLinearIndependentOfCardEqFinrank", "LinearMap.linearEquivOfInjective"}
# JB124: Projections and complements, Extension from complementary subspaces.
READABLE |= {"LinearMap.IsProj", "LinearMap.ofIsCompl", "LinearMap.ofIsComplProd", "LinearMap.ofIsComplProdEquiv", "Submodule.isComplEquivProj", "Submodule.isIdempotentElemEquiv"}
# JB123: Linear extension from a free space, Linear sums and transport.
READABLE |= {"Finsupp.lift", "Finsupp.llift", "Finsupp.lsum", "Finsupp.lcongr", "Submodule.mulLeftMap", "Submodule.mulRightMap", "LinearMap.splittingOfFinsuppSurjective"}
# JB122: Continuous transport of alternating operations, Variation of alternating pullbacks.
READABLE |= {"ContinuousAlternatingMap.compContinuousLinearMapCLM", "ContinuousLinearEquiv.continuousAlternatingMapCongr", "ContinuousLinearEquiv.continuousAlternatingMapCongrRight", "ContinuousLinearEquiv.continuousAlternatingMapCongrLeft", "ContinuousAlternatingMap.fderivCompContinuousLinearMap", "ContinuousAlternatingMap.fderivCompContinuousLinearMapCLM", "ContinuousMultilinearMap.fderivCompContinuousLinearMap"}
# JB121: Nullary alternating operations, Transposing multilinear families.
READABLE |= {"ContinuousAlternatingMap.constOfIsEmpty", "ContinuousAlternatingMap.constOfIsEmptyLIE", "ContinuousAlternatingMap.apply", "ContinuousLinearMap.flipAlternating", "ContinuousAlternatingMap.toContinuousMultilinearMapCLM", "ContinuousLinearMap.flipMultilinear", "ContinuousLinearMap.flipMultilinearEquivₗ", "ContinuousLinearMap.flipMultilinearEquiv"}
# JB120: Multilinear maps into finite products, Alternating maps into finite products.
READABLE |= {"ContinuousMultilinearMap.prodL", "ContinuousMultilinearMap.piₗᵢ", "ContinuousMultilinearMap.piLinearEquiv", "ContinuousMultilinearMap.prod", "ContinuousAlternatingMap.prodLIE", "ContinuousAlternatingMap.piLIE", "ContinuousAlternatingMap.piLinearEquiv"}
# JB119: Fourier operators on integrable functions, Fourier integrals on the real line.
READABLE |= {"Real.Lp.fourierTransform", "Real.Lp.fourierTransformInv", "Real.Lp.fourierTransformCLM", "Real.Lp.fourierTransformInvCLM", "Fourier.fourierIntegral", "VectorFourier.fourierIntegral"}
# JB118: Multiplicative Haar extensions, Additive Haar extensions.
READABLE |= {"TopologicalGroup.IsSES.pullback", "TopologicalGroup.IsSES.pushforward", "TopologicalGroup.IsSES.integrate", "TopologicalGroup.IsSES.inducedMeasure", "TopologicalAddGroup.IsSES.pullback", "TopologicalAddGroup.IsSES.pushforward", "TopologicalAddGroup.IsSES.integrate", "TopologicalAddGroup.IsSES.inducedMeasure"}
# JB117: Cofibrant objects modulo homotopy, Bifibrant objects and inclusions.
READABLE |= {"HomotopicalAlgebra.BifibrantObject.toHoCat", "HomotopicalAlgebra.CofibrantObject.HoCat.ιCompResolutionNatTrans", "HomotopicalAlgebra.BifibrantObject.ιCofibrantObjectLocalizerMorphism", "HomotopicalAlgebra.BifibrantObject.ιFibrantObjectLocalizerMorphism", "HomotopicalAlgebra.BifibrantObject.localizerMorphism", "HomotopicalAlgebra.CofibrantObject.HoCat.localizerMorphismResolution", "HomotopicalAlgebra.CofibrantObject.toHoCatLocalizerMorphism"}
# JB116: Cofibrant resolutions and localization, Fibrant resolutions and localization.
READABLE |= {"HomotopicalAlgebra.CofibrantObject.localizerMorphism", "HomotopicalAlgebra.CofibrantObject.HoCat.resolutionMap", "HomotopicalAlgebra.CofibrantObject.HoCat.toLocalization", "HomotopicalAlgebra.CofibrantObject.HoCat.resolutionCompToLocalizationNatTrans", "HomotopicalAlgebra.CofibrantObject.HoCat.pResolutionObj", "HomotopicalAlgebra.CofibrantObject.toHoCat", "HomotopicalAlgebra.FibrantObject.localizerMorphism", "HomotopicalAlgebra.FibrantObject.HoCat.resolutionMap", "HomotopicalAlgebra.FibrantObject.HoCat.toLocalization", "HomotopicalAlgebra.FibrantObject.HoCat.resolutionCompToLocalizationNatTrans", "HomotopicalAlgebra.FibrantObject.HoCat.iResolutionObj", "HomotopicalAlgebra.FibrantObject.toHoCat"}
# JB115: Duality of simplicial objects, Duality and augmentation.
READABLE |= {"CategoryTheory.SimplicialObject.Augmented.rightOp", "CategoryTheory.CosimplicialObject.Augmented.leftOp", "CategoryTheory.cosimplicialSimplicialEquiv", "CategoryTheory.simplicialCosimplicialEquiv", "CategoryTheory.CosimplicialObject.Augmented.leftOpRightOpIso", "CategoryTheory.SimplicialObject.Augmented.rightOpLeftOpIso", "CategoryTheory.simplicialToCosimplicialAugmented", "CategoryTheory.cosimplicialToSimplicialAugmented", "CategoryTheory.simplicialCosimplicialAugmentedEquiv"}
# JB114: Augmented simplicial objects and diagrams, Augmented cosimplicial objects and diagrams.
READABLE |= {"AugmentedSimplexCategory.equivAugmentedSimplicialObject", "AugmentedSimplexCategory.equivAugmentedSimplicialObjectFunctorCompDropIso", "AugmentedSimplexCategory.equivAugmentedSimplicialObjectFunctorCompPointIso", "AugmentedSimplexCategory.equivAugmentedSimplicialObjectFunctorCompToArrowIso", "AugmentedSimplexCategory.equivAugmentedCosimplicialObject", "AugmentedSimplexCategory.equivAugmentedCosimplicialObjectFunctorCompDropIso", "AugmentedSimplexCategory.equivAugmentedCosimplicialObjectFunctorCompPointIso", "AugmentedSimplexCategory.equivAugmentedCosimplicialObjectFunctorCompToArrowIso"}
# JB113: Mixed bilinear maps, Tensor products over a ring and its algebra.
READABLE |= {"Submodule.toBaseChange", "TensorProduct.AlgebraTensorModule.cancelBaseChange", "TensorProduct.AlgebraTensorModule.distribBaseChange", "TensorProduct.AlgebraTensorModule.assoc", "TensorProduct.AlgebraTensorModule.leftComm", "TensorProduct.AlgebraTensorModule.rightComm", "TensorProduct.AlgebraTensorModule.mapBilinear", "TensorProduct.AlgebraTensorModule.homTensorHomMap", "TensorProduct.AlgebraTensorModule.curry", "TensorProduct.AlgebraTensorModule.lcurry", "TensorProduct.AlgebraTensorModule.lift", "TensorProduct.AlgebraTensorModule.uncurry"}
# JB112: Binary products and four tensor factors, Tensor products with finite products.
READABLE |= {"TensorProduct.prodLeft", "TensorProduct.prodRight", "TensorProduct.tensorTensorTensorComm", "TensorProduct.tensorTensorTensorAssoc", "TensorProduct.piLeft", "TensorProduct.piRight", "TensorProduct.piRightHom", "TensorProduct.piScalarRight", "TensorProduct.piScalarRightHom"}
# JB111: Tensor products of quotients, Tensor products and scalar quotients.
READABLE |= {"TensorProduct.quotTensorEquivQuotSMul", "TensorProduct.tensorQuotEquivQuotSMul", "TensorProduct.AlgebraTensorModule.tensorQuotientEquiv", "TensorProduct.quotientTensorEquiv", "TensorProduct.quotientTensorQuotientEquiv", "TensorProduct.tensorQuotientEquiv", "TensorProduct.tensorQuotMapSMulEquivTensorQuot", "TensorProduct.mapIncl"}
# JB110: Left tensor products of exact pairs, Right tensor products of exact pairs.
READABLE |= {"lTensor.inverse_of_rightInverse", "rTensor.inverse_of_rightInverse", "lTensor.inverse", "rTensor.inverse", "lTensor.equiv", "lTensor.linearEquiv_of_rightInverse", "rTensor.equiv", "rTensor.linearEquiv_of_rightInverse"}
# JB109: The tensor product universal property, Tensor products of module maps.
READABLE |= {"TensorProduct.lift", "TensorProduct.curry", "TensorProduct.uncurry", "TensorProduct.liftAddHom", "TensorProduct.lcurry", "TensorProduct.mapBilinear", "TensorProduct.homTensorHomMap", "TensorProduct.lTensorHomToHomLTensor", "TensorProduct.rTensorHomToHomRTensor", "LinearMap.lTensorHom", "LinearMap.rTensorHom"}
# JB108: Bases over principal ideal domains, Bases in Smith normal form.
READABLE |= {"Ideal.smithCoeffs", "Submodule.smithNormalFormCoeffs", "Ideal.ringBasis", "Ideal.selfBasis", "Submodule.smithNormalFormBotBasis", "Submodule.smithNormalFormTopBasis", "Submodule.basisOfPid", "Module.basisOfFiniteTypeTorsionFree", "Module.basisOfFiniteTypeTorsionFree'", "Submodule.basisOfPidOfLE", "Submodule.basisOfPidOfLESpan", "Submodule.smithNormalForm", "Submodule.smithNormalFormOfLE"}
# JB107: Tensor entries of finitely supported families, Tensor products with scalar families.
READABLE |= {"TensorProduct.finsuppScalarRight", "finsuppTensorFinsupp'", "TensorProduct.finsuppRight", "TensorProduct.finsuppLeft", "TensorProduct.finsuppScalarLeft", "finsuppTensorFinsuppLid", "finsuppTensorFinsuppRid", "finsuppTensorFinsupp"}
# JB106: Stereographic projection, Charts and tangent planes of spheres.
READABLE |= {"stereographic", "stereoInvFun", "stereoToFun", "stereographic'", "mvfderiv"}
# JB105: Conditional distribution kernels, Rational and real distribution functions.
READABLE |= {"ProbabilityTheory.IsCondKernelCDF", "ProbabilityTheory.IsRatCondKernelCDFAux", "ProbabilityTheory.IsRatCondKernelCDF", "ProbabilityTheory.condCDF", "ProbabilityTheory.IsMeasurableRatCDF.stieltjesFunction", "ProbabilityTheory.IsCondKernelCDF.toKernel", "ProbabilityTheory.stieltjesOfMeasurableRat"}
# JB104: Copy and interchange kernels, Restriction and summation of kernels.
READABLE |= {"ProbabilityTheory.Kernel.copy", "ProbabilityTheory.Kernel.swap", "ProbabilityTheory.Kernel.restrict", "ProbabilityTheory.Kernel.sum", "ProbabilityTheory.Kernel.boolKernel", "ProbabilityTheory.IsDeterministic"}
# JB103: Independence of kernel observations, Pairs of kernel observations.
READABLE |= {"ProbabilityTheory.Kernel.IndepFun", "ProbabilityTheory.Kernel.iIndepFun", "ProbabilityTheory.Kernel.Indep", "ProbabilityTheory.Kernel.iIndep", "ProbabilityTheory.Kernel.IndepSets", "ProbabilityTheory.Kernel.iIndepSets"}
# JB102: Coordinates of cubical loops, Loop spaces of loop spaces.
READABLE |= {"GenLoop", "GenLoop.const", "Cube.boundary", "GenLoop.Homotopic", "GenLoop.transAt", "GenLoop.currySum", "GenLoop.symmAt", "GenLoop.genLoopGenLoopEquiv", "GenLoop.uncurry", "GenLoop.cCompInsert"}
# JB101: Changes of variables for indexed maps, Constant maps and scaling.
READABLE |= {"LinearMap.compAlternatingMap", "LinearMap.compMultilinearMap", "MultilinearMap.compLinearMap", "AlternatingMap.compLinearMap", "AlternatingMap.constLinearEquivOfIsEmpty", "AlternatingMap.constOfIsEmpty", "AlternatingMap.domLCongr", "AlternatingMap.smulRight", "LinearEquiv.multilinearMapCongrLeft", "LinearEquiv.alternatingMapCongrRight", "MultilinearMap.constLinearEquivOfIsEmpty", "AlternatingMap.toMultilinearMapLM", "LinearEquiv.multilinearMapCongrRight"}
# JB100: Forgetting alternation, Composition and transport of alternating operations.
READABLE |= {"ContinuousAlternatingMap.compContinuousLinearMap", "ContinuousLinearMap.compContinuousAlternatingMap", "ContinuousMultilinearMap.compContinuousLinearMap", "ContinuousLinearMap.compContinuousMultilinearMap", "ContinuousAlternatingMap.toAlternatingMap", "ContinuousAlternatingMap.toContinuousLinearMap", "ContinuousMultilinearMap.toContinuousLinearMap", "ContinuousAlternatingMap.toContinuousMultilinearMapLI", "ContinuousAlternatingMap.toContinuousMultilinearMapLinear", "ContinuousAlternatingMap.toMultilinearAddHom", "ContinuousLinearEquiv.continuousAlternatingMapCongrRightEquiv", "ContinuousLinearEquiv.continuousAlternatingMapCongrLeftEquiv", "ContinuousLinearEquiv.continuousAlternatingMapCongrEquiv"}
# JB99: Currying continuous multilinear forms, Continuous forms of arity zero and one.
READABLE |= {"continuousMultilinearCurryFin1", "continuousMultilinearCurryFin0", "ContinuousMultilinearMap.curryLeft", "ContinuousMultilinearMap.curryRight", "ContinuousMultilinearMap.curry0", "ContinuousMultilinearMap.uncurry0", "continuousMultilinearCurryLeftEquiv", "continuousMultilinearCurryRightEquiv", "ContinuousMultilinearMap.currySum", "ContinuousMultilinearMap.uncurrySum", "ContinuousMultilinearMap.currySumEquiv"}
# JB98: Tensoring continuous operators, Norms and bases of tensor products.
READABLE |= {"TensorProduct.mapL", "ContinuousLinearMap.lTensor", "ContinuousLinearMap.rTensor", "TensorProduct.congrL", "TensorProduct.mkL", "OrthonormalBasis.tensorProduct"}
# JB97: Canonical tensor isometries, Tensor products of isometries.
READABLE |= {"TensorProduct.commIsometry", "TensorProduct.lidIsometry", "TensorProduct.ridIsometry", "TensorProduct.congrIsometry", "TensorProduct.mapIsometry", "LinearIsometry.lTensor", "LinearIsometry.rTensor", "LinearIsometryEquiv.lTensor", "LinearIsometryEquiv.rTensor", "TensorProduct.assocIsometry", "TensorProduct.mapInclIsometry"}
# JB96: Contractions and the hyperbolic form, Dual bases and finite support.
READABLE |= {"contractLeft", "contractRight", "QuadraticForm.dualProd", "LinearMap.dualProd", "Module.DualBases", "Module.DualBases.coeffs", "Module.DualBases.lc"}
# JB95: Duality on tensor products, Tensor products of hom spaces.
READABLE |= {"TensorProduct.dualDistrib", "Module.dualProdDualEquivDual", "TensorProduct.dualDistribEquiv", "dualTensorHom", "dualTensorHomEquiv", "dualTensorHomEquivOfBasis", "homTensorHomEquiv", "lTensorHomEquivHomLTensor", "rTensorHomEquivHomRTensor"}
# JB94: Duals of subspaces and quotients, Order reversal by annihilators.
READABLE |= {"Subspace.dualEquivDual", "Subspace.quotAnnihilatorEquiv", "Subspace.quotDualEquivAnnihilator", "Subspace.quotEquivAnnihilator", "Subspace.dualQuotDistrib", "Subspace.orderIsoFiniteCodimDim", "Subspace.orderIsoFiniteDimensional", "Module.mapEvalEquiv"}
# JB93: Annihilators and restriction of functionals, Transposes and algebraic dual isomorphisms.
READABLE |= {"Submodule.dualAnnihilator", "Submodule.dualCoannihilator", "Submodule.dualRestrict", "Subspace.dualLift", "Module.Dual.transpose", "LinearMap.dualMap", "LinearEquiv.dualMap", "Module.evalEquiv", "Submodule.dualQuotEquivDualAnnihilator", "Submodule.dualPairing", "Submodule.dualCopairing"}
# JB92: Products of finite real orthonormal bases, Orthogonalization of ordered bases.
READABLE |= {"OrthonormalBasis.prod", "OrthonormalBasis.tensorProduct", "OrthonormalBasis.exteriorPower", "EuclideanSpace.basisFun", "InnerProductSpace.gramSchmidtBasis", "InnerProductSpace.gramSchmidtOrthonormalBasis", "FiniteDimensional.basisSingleton", "FiniteDimensional.orthonormalBasisSingleton"}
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
# Finite supports
# Project directly from the model.
# Constructing partial inverses
# Project directly from the model.
# Quadratic integer multiplication
# Project directly from the model.
# First order satisfaction
# Project directly from the model.
# Atoms and lists
# Project directly from the model.
# Terminal and nonterminal symbols
# Project directly from the model.
# Successors of finite indices
# Project directly from the model.
# Values of ordinal notations
# Project directly from the model.
# Embeddings and tagged sums
# Project directly from the model.
# Lifting symmetric functions
# Project directly from the model.
# Edges and neighbours
# Project directly from the model.
# Describing unordered pairs
# Project directly from the model.
# Lexicographic orders on disjoint unions
# Project directly from the model.
# The order on a disjoint union
# Project directly from the model.
# Disjoint finite unions
# Project directly from the model.
# Set decompositions by membership
# Project directly from the model.
# Embeddings of disjoint unions
# Project directly from the model.
# Recovering summands
# Project directly from the model.
# Graph, order and arithmetic symbols
# Project directly from the model.
# Finite evidence of partial computation
# Project directly from the model.
# States visited by a transition
# Project directly from the model.
# The symbols of the language of rings
# Project directly from the model.
# The standard interpretation of the field axioms
# Project directly from the model.
# Counting distinct entries
# Project directly from the model.
# Products from real coordinates
# Project directly from the model.
# Cardinalities in the Dyson transform
# Project directly from the model.
# Prepending an edge to a walk
# Project directly from the model.
# Units from coprime representatives
# Project directly from the model.
# The sign of a difference
# Project directly from the model.
# Lookup in finite dictionaries
# Project directly from the model.
# Splitting dependent sums
# Project directly from the model.
# Products and functions on disjoint unions
# Project directly from the model.
# Bijections of disjoint unions
# Project directly from the model.
# Letterwise images of regular expressions
# Project directly from the model.
# Pushforward of a covering family
# Project directly from the model.
# Restriction of scalars and submodules of sheaves
# Project directly from the model.
# Inclusions of bounded derived categories
# Project directly from the model.
# Composing and reversing homotopies
# Project directly from the model.
# Images and left exact functors
# Project directly from the model.
# Factorization of derivations
# Project directly from the model.
# Reflections and root system equivalences
# Project directly from the model.
# The orthogonal complement of inner derivations
# Project directly from the model.
# Equivalent Lie algebra extensions
# Project directly from the model.
# Projections onto adjoint summands
# Project directly from the model.
# Derivations from Lie gradings
# Project directly from the model.
# Scalar extension of Lie derivations
# Project directly from the model.
# Relations and weights
# Project directly from the model.
# Lie derivations and the exponential
# Project directly from the model.
# Changes of basis in matrix Lie algebras
# Project directly from the model.
# Characters and products of Lie algebras
# Project directly from the model.
# The ideal of defining relations
# Project directly from the model.
# Relations of a Cartan matrix
# Project directly from the model.
# Fixed sets of field adjunction
# Project directly from the model.
# Factoring cones of commutative monoids
# Project directly from the model.
# Factoring cones of monoids
# Project directly from the model.
# Factoring cones of groups
# Project directly from the model.
# Sections over pairs of localized elements
# Project directly from the model.
# Roots of unity and Kummer automorphisms
# Project directly from the model.
# The defining relations of an HNN extension
# Project directly from the model.
# Inverses of equivariant semiring maps
# Project directly from the model.
# Bundling equivariant maps
# Project directly from the model.
# Invariant subsets under actions
# Project directly from the model.
# Iwasawa structures on finite permutation groups
# Project directly from the model.
# Group quotient comparisons
# Project directly from the model.
# Cycle encodings
# Project directly from the model.
# Iterated wreath products
# Project directly from the model.
# Regular wreath products
# Project directly from the model.
# Neutral actions in Ore localization
# Project directly from the model.
# Commutative Ore localization
# Project directly from the model.
# Localization and representative induction
# Project directly from the model.
# Localization and representative induction
# Project directly from the model.
# Units and powers in Ore localization
# Project directly from the model.
# Units and powers in Ore localization
# Project directly from the model.
# Sections of group extensions
# Project directly from the model.
# Sections of group extensions
# Project directly from the model.
# Fixed denominators in localizations
# Project directly from the model.
# Fixed denominators in localizations
# Project directly from the model.
# Products and generation of congruences
# Project directly from the model.
# Products and generation of congruences
# Project directly from the model.
# Galois bases and splitting field maps
# Project directly from the model.
# Restriction in the Galois system
# Project directly from the model.
# Generators and coordinates in field extensions
# Project directly from the model.
# Stages of the field embedding filtration
# Project directly from the model.
# Unions of chains of partial field embeddings
# Project directly from the model.
# Embeddings in towers
# Project directly from the model.
# Embedding sets of field extensions
# Project directly from the model.
# Recovering a root of unity from its action
# Project directly from the model.
# Scaling an adjoined root
# Project directly from the model.
# Comparisons of splitting fields
# Project directly from the model.
# Injective polynomial self maps
# Project directly from the model.
# The perfect closure
# Project directly from the model.
# Translation and descent of rational functions
# Project directly from the model.
# The presentation as a coequalizer
# Project directly from the model.
# Restrictions of linear functors
# Project directly from the model.
# Objects used in lower truncation
# Project directly from the model.
# Identity maps and homotopies
# Project directly from the model.
# The differential as a cocycle
# Project directly from the model.
# Scalar multiplication in filtered colimits
# Project directly from the model.
# Pointwise scalar multiplication
# Project directly from the model.
# Pullback by sheafification
# Project directly from the model.
# Pushforwards along an equivalence
# Project directly from the model.
# Adjunction on a slice site
# Project directly from the model.
# Free sheaves and sections
# Project directly from the model.
# Isomorphic continuous functors
# Project directly from the model.
# Pullback along composites
# Project directly from the model.
# Construction of pullback by sheafification
# Project directly from the model.
# Adjunctions between slices
# Project directly from the model.
# Identity maps of ringed sites
# Project directly from the model.
# Submodules and restriction of scalars
# Project directly from the model.
# Covers from module presentations
# Project directly from the model.
# Shrinking local presentations
# Project directly from the model.
# Free module sheaves
# Project directly from the model.
# Exact pairs of module maps
# Project directly from the model.
# Scaling and reversing homotopies
# Project directly from the model.
# The kernel at the truncation boundary
# Project directly from the model.
# Universal maps for extended complexes
# Project directly from the model.
# Universal maps for extended complexes
# Project directly from the model.
# Homology via the cokernel
# Project directly from the model.
# Homology via the kernel
# Project directly from the model.
# Homology with one zero arrow
# Project directly from the model.
# The selected homology data
# Project directly from the model.
# Local bijections of module presheaves
# Project directly from the model.
# Forgetting scalars after sheafification
# Project directly from the model.
# Forgetful functors on sheaves of modules
# Project directly from the model.
# Pullback of free module presheaves
# Project directly from the model.
# Underlying presheaves and pushforward
# Project directly from the model.
# Limits and colimits of module presheaves
# Project directly from the model.
# Free presentations of module presheaves
# Project directly from the model.
# Sections of module presheaves
# Project directly from the model.
# Module projections and projective resolutions
# Project directly from the model.
# Linear extensions to free categories
# Project directly from the model.
# Bases of extensions and endomorphisms
# Project directly from the model.
# Kernels and cokernels of modules
# Project directly from the model.
# Image factorizations of modules
# Project directly from the model.
# Underlying monoid limits of commutative groups
# Project directly from the model.
# Kernel subobjects and finite abelian groups
# Project directly from the model.
# Lifting left exact functors
# Project directly from the model.
# Recovering left exact functors into abelian groups
# Project directly from the model.
# Representatives of filtered colimits
# Project directly from the model.
# Representatives of filtered colimits
# Project directly from the model.
# Projections of compatible families
# Project directly from the model.
# Projections of compatible families
# Project directly from the model.
# Presentations of abelian group colimits
# Project directly from the model.
# Universe lifts of abelian group colimits
# Project directly from the model.
# Subgroups and quotient groups
# Project directly from the model.
# Kernels and cokernels of abelian groups
# Project directly from the model.
# Automorphisms of types
# Project directly from the model.
# Group isomorphisms and equivalences
# Project directly from the model.
# Free additive monoids
# Project directly from the model.
# Underlying additive limits of rings
# Project directly from the model.
# Equalizers after extension of scalars
# Project directly from the model.
# Products after extension of scalars
# Project directly from the model.
# Filtered descent for semirings
# Project directly from the model.
# Limits of semirings
# Project directly from the model.
# Limits of additive monoids
# Project directly from the model.
# Limits of monoids
# Project directly from the model.
# Filtered colimits of commutative monoids
# Project directly from the model.
# Filtered colimits of monoids
# Project directly from the model.
# Initial and terminal rings
# Project directly from the model.
# Equivalences from ring isomorphisms
# Project directly from the model.
# Corepresentations of forgetful functors
# Project directly from the model.
# Equivalences from monoid isomorphisms
# Project directly from the model.
# Comparisons of finite type algebras
# Project directly from the model.
# Sections of algebra diagrams
# Project directly from the model.
# Finite module presentations
# Project directly from the model.
# Equivalences from semigroup isomorphisms
# Project directly from the model.
# Unit comparisons for forgetful functors
# Project directly from the model.
# Cohomology classes of the Hom complex
# Project directly from the model.
# Composition on bounded below homotopy categories
# Project directly from the model.
# Triple totalization with right association
# Project directly from the model.
# Triple totalization with left association
# Project directly from the model.
# The tensor unit of cochain complexes
# Project directly from the model.
# Factorization through localization
# Project directly from the model.
# Reduction of resolutions
# Project directly from the model.
# Descent from a total complex
# Project directly from the model.
# Descent from a total complex
# Project directly from the model.
# Shifts of double complexes
# Project directly from the model.
# Homotopies in the second variable
# Project directly from the model.
# Homotopies in the first variable
# Project directly from the model.
# The projection in the injective factorization
# Project directly from the model.
# Degreewise lifts of cochain maps
# Project directly from the model.
# Functors on complexes
# Project directly from the model.
# Naturality of homology segments
# Project directly from the model.
# Segments of the long exact sequence
# Project directly from the model.
# Comparisons on the first page
# Project directly from the model.
# Cycle representatives in integer modules
# Project directly from the model.
# Ideal diagrams for local cohomology
# Project directly from the model.
# Right homology maps
# Project directly from the model.
# Left homology maps
# Project directly from the model.
# Right homology of boundaries
# Project directly from the model.
# Left homology of boundaries
# Project directly from the model.
# Graded homology and comparison
# Project directly from the model.
# Splitting the biproduct sequence
# Project directly from the model.
# Short complexes with zero endpoints
# Project directly from the model.
# Splitting short exact sequences
# Project directly from the model.
# Obtaining the other half of a splitting
# Project directly from the model.
# Kernels and cokernels from splittings
# Project directly from the model.
# Cokernels in the snake diagram
# Project directly from the model.
# Kernels in the snake diagram
# Project directly from the model.
# Duality in the snake diagram
# Project directly from the model.
# Homology at a truncation boundary
# Project directly from the model.
# Degreewise splittings under extension
# Project directly from the model.
# Embeddings of complex shapes
# Project directly from the model.
# Homotopies on extended complexes
# Project directly from the model.
# Maps into an extended complex
# Project directly from the model.
# Zero extension of components
# Project directly from the model.
# Extension of complexes and evaluation
# Project directly from the model.
# Extension of upper truncations
# Project directly from the model.
# Naturality of truncation maps
# Project directly from the model.
# Components of lower truncations
# Project directly from the model.
# Components of upper truncations
# Project directly from the model.
# Homology away from the connecting arrow
# Project directly from the model.
# Recovering connected complexes
# Project directly from the model.
# Bounded below complexes of injectives
# Project directly from the model.
# Extension classes in the standard derived category
# Project directly from the model.
# Exact sequences of extension groups
# Project directly from the model.
# Bounded below acyclic complexes
# Project directly from the model.
# Exact sequences in the derived category
# Project directly from the model.
# Single complexes in the derived category
# Project directly from the model.
# Null homotopic cochain maps
# Project directly from the model.
# Cylinder homotopies
# Project directly from the model.
# Single complexes in the bounded below category
# Project directly from the model.
# Single complexes in homotopy categories
# Project directly from the model.
# Endpoints of bounded below cochain complexes
# Project directly from the model.
# Cones of composites
# Project directly from the model.
# Degreewise split triangles and rotations
# Project directly from the model.
# Mapping cone identities up to homotopy
# Project directly from the model.
# Rotating the mapping cocone
# Project directly from the model.
# Homotopies into a mapping cone
# Project directly from the model.
# Homotopies out of a mapping cone
# Project directly from the model.
# Cocycles on the mapping cocone
# Project directly from the model.
# Cocycles on the mapping cone
# Project directly from the model.
# Constructing a null homotopy by induction
# Project directly from the model.
# Shifting cochain homotopies
# Project directly from the model.
# Homology of homotopy equivalent complexes
# Project directly from the model.
# Fully faithful functors and homotopies
# Project directly from the model.
# Representatives in the homotopy category
# Project directly from the model.
# Homotopies and differences
# Project directly from the model.
# Null homotopies involving acyclic complexes
# Project directly from the model.
# Isomorphisms in the homotopy category
# Project directly from the model.
# Cohomology and homotopy classes
# Project directly from the model.
# Simultaneous shifts of source and target
# Project directly from the model.
# Restricting agreement of cochains
# Project directly from the model.
# Passing to cohomology classes
# Project directly from the model.
# Shifted maps as cocycles
# Project directly from the model.
# Linear changes of cochain degree
# Project directly from the model.
# Homology of the alternating constant complex
# Project directly from the model.
# Reversal of complex degrees
# Project directly from the model.
# Opposites of cochain homotopies
# Project directly from the model.
# Pointwise extensions for Day functors
# Project directly from the model.
# Pointwise convolution cocones
# Project directly from the model.
# External products and Kan extensions on the right
# Project directly from the model.
# External products and Kan extensions on the left
# Project directly from the model.
# Day convolution and Kan extensions
# Project directly from the model.
# Monoidal structure from bifunctors
# Project directly from the model.
# Inducing a monoidal structure
# Project directly from the model.
# Actions by endofunctors
# Project directly from the model.
# Pullbacks of formal coproducts
# Project directly from the model.
# Initial types
# Project directly from the model.
# Monoidal structure on the identity
# Project directly from the model.
# Recovering strong monoidal comparisons
# Project directly from the model.
# Monoids underlying internal groups
# Project directly from the model.
# Tensor and internal hom
# Project directly from the model.
# Balanced tensor products of bimodules
# Project directly from the model.
# Lax braided functor comparisons
# Project directly from the model.
# Bimodule identities and underlying maps
# Project directly from the model.
# Bimonoid objects in braided categories
# Project directly from the model.
# Lifting limits of monoids
# Project directly from the model.
# The empty tensor word
# Project directly from the model.
# Evaluation of tensor words
# Project directly from the model.
# Normal forms of tensor words
# Project directly from the model.
# Forgetting opposite monoids
# Project directly from the model.
# Cartesian closed categories with zero objects
# Project directly from the model.
# Tensoring identity maps in the monoidal center
# Project directly from the model.
# Associativity and units in the monoidal center
# Project directly from the model.
# Compositions of discrete monoidal functors
# Project directly from the model.
# Products of small categories
# Project directly from the model.
# Actions on sets of morphisms
# Project directly from the model.
# Morphisms of internal additive modules
# Project directly from the model.
# Morphisms of internal modules
# Project directly from the model.
# Internal additive group homomorphisms
# Project directly from the model.
# Reconstructing structured arrows
# Project directly from the model.
# Lifting group homomorphisms
# Project directly from the model.
# Lifting monoid homomorphisms
# Project directly from the model.
# Lifting underlying isomorphisms
# Project directly from the model.
# Identity arrows of internal monoids and comonoids
# Project directly from the model.
# Isomorphisms of internal groups
# Project directly from the model.
# Forgetting internal algebraic structure
# Project directly from the model.
# Groups internal to types
# Project directly from the model.
# Yoneda images of internal algebraic objects
# Project directly from the model.
# Initial objects in cartesian closed categories
# Project directly from the model.
# Uniqueness of dual objects
# Project directly from the model.
# Duals of isomorphic objects
# Project directly from the model.
# Transport of octahedra
# Project directly from the model.
# The six terms of the homology sequence
# Project directly from the model.
# Weak kernels of distinguished triangles
# Project directly from the model.
# Reindexing spectral objects
# Project directly from the model.
# Opposite triangles and rotation
# Project directly from the model.
# Orthogonality on full subcategories
# Project directly from the model.
# Spectral objects of a t-structure
# Project directly from the model.
# Extended integer truncations
# Project directly from the model.
# Commuting truncations
# Project directly from the model.
# Adjacent truncation indices
# Project directly from the model.
# Rotating triangles and shifting
# Project directly from the model.
# Determination by graded tensor summands
# Project directly from the model.
# Degree arithmetic in the triangle identity
# Project directly from the model.
# Triple graded tensors with right association
# Project directly from the model.
# Triple graded tensors with left association
# Project directly from the model.
# A single degree in the right argument
# Project directly from the model.
# A single degree in the left argument
# Project directly from the model.
# Isomorphisms of graded functors
# Project directly from the model.
# Coproducts along composite degree maps
# Project directly from the model.
# Coproducts over degree fibers
# Project directly from the model.
# Tensor products of graded objects
# Project directly from the model.
# Components of the graded tensor unit
# Project directly from the model.
# Matrices of orthogonal families
# Project directly from the model.
# Equality in the Freyd quotient
# Project directly from the model.
# Coyoneda for abelian groups
# Project directly from the model.
# Eliminating an invertible block
# Project directly from the model.
# Equivalent presentations
# Project directly from the model.
# Adjoint presentations
# Project directly from the model.
# Biproduct decompositions of split arrows
# Project directly from the model.
# Biproducts from products and coproducts
# Project directly from the model.
# Universal conditions on binary bicones
# Project directly from the model.
# Cokernel conditions on binary bicones
# Project directly from the model.
# Kernel conditions on binary bicones
# Project directly from the model.
# Cokernels in the right Freyd category
# Project directly from the model.
# The iterated additive envelope
# Project directly from the model.
# Extensions to additive envelopes
# Project directly from the model.
# Matrices of morphisms
# Project directly from the model.
# Endomorphisms in opposite coordinates
# Project directly from the model.
# Retracts of internally projective objects
# Project directly from the model.
# Forks of resolutions
# Project directly from the model.
# Commutative group objects
# Project directly from the model.
# Additive Yoneda components
# Project directly from the model.
# Addition from biproducts
# Project directly from the model.
# Evaluating natural transformations
# Project directly from the model.
# Opposite morphisms
# Project directly from the model.
# Additive composition
# Project directly from the model.
# Homotopies of differences
# Project directly from the model.
# Composing with identity homotopies
# Project directly from the model.
# Composing with identity homotopies
# Project directly from the model.
# Composing arrow homotopies
# Project directly from the model.
# Composing arrow homotopies
# Project directly from the model.
# Adding arrow homotopies
# Project directly from the model.
# Adding arrow homotopies
# Project directly from the model.
# Diagonals of arrow homotopies
# Project directly from the model.
# Diagonals of arrow homotopies
# Project directly from the model.
# Iterated slices
# Project directly from the model.
# Representing subobjects
# Project directly from the model.
# Subobject classifiers
# Project directly from the model.
# Bounds on monomorphisms
# Project directly from the model.
# Factorization through monomorphisms
# Project directly from the model.
# Images of coproduct maps
# Project directly from the model.
# Pullback squares
# Project directly from the model.
# Pullbacks of extremal monomorphisms
# Project directly from the model.
# Extremal monomorphisms
# Project directly from the model.
# Pulling back monomorphisms
# Project directly from the model.
# Functoriality for monomorphisms
# Project directly from the model.
# Chain conditions on subobjects
# Project directly from the model.
# Subobject orders
# Project directly from the model.
# Direct and inverse images
# Project directly from the model.
# Functors on subobjects
# Project directly from the model.
# Transporting subobjects
# Project directly from the model.
# Representatives of subobjects
# Project directly from the model.
# Lifting projected subobjects
# Project directly from the model.
# Subobjects and quotients in comma categories
# Project directly from the model.
# The order on subobjects
# Project directly from the model.
# Injective presentations
# Project directly from the model.
# Exact functors and Serre localization
# Project directly from the model.
# Filtered subobjects
# Project directly from the model.
# Factoring through the coimage
# Project directly from the model.
# Reaching the top subobject
# Project directly from the model.
# Iterating subobjects
# Project directly from the model.
# Computing extension groups
# Project directly from the model.
# Extension classes
# Project directly from the model.
# Extension classes
# Project directly from the model.
# Augmentations of resolutions
# Project directly from the model.
# Augmentations of resolutions
# Project directly from the model.
# Homotopies of descents
# Project directly from the model.
# Injective comparison homotopies
# Project directly from the model.
# Projective comparison homotopies
# Project directly from the model.
# Injective resolution comparison maps
# Project directly from the model.
# Projective resolution comparison maps
# Project directly from the model.
# Pullbacks and pushouts in abelian categories
# Project directly from the model.
# Mapping pseudoelements
# Project directly from the model.
# Kernels of preradicals
# Project directly from the model.
# Kernels of preradicals
# Project directly from the model.
# The kernel and cokernel sequence
# Project directly from the model.
# Subobjects and quotients
# Project directly from the model.
# Comparing images
# Project directly from the model.
# Abelian duality
# Project directly from the model.
# Abelian duality
# Project directly from the model.
# Abelian duality
# Project directly from the model.
# Abelian duality
# Project directly from the model.
# Initial functor transport
# Project directly from the model.
# Final functor transport
# Project directly from the model.
# Extending a functor of presheaves
# Project directly from the model.
# Representables over a colimit
# Project directly from the model.
# Maps out of representable colimits
# Project directly from the model.
# Presentations of parallel arrows
# Project directly from the model.
# Full embeddings into presheaves
# Project directly from the model.
# Equivalences of ind-categories
# Project directly from the model.
# Ind-objects
# Project directly from the model.
# Universal elements
# Project directly from the model.
# Presentations by representables
# Project directly from the model.
# Representable colimits
# Project directly from the model.
# Connected diagrams of costructured arrows
# Project directly from the model.
# Interchanging presheaf diagrams
# Project directly from the model.
# Interchanging presheaf diagrams
# Project directly from the model.
# Lifting structured arrows
# Project directly from the model.
# Pointwise pullbacks
# Project directly from the model.
# Images of natural transformations
# Project directly from the model.
# Presenting weighted cones
# Project directly from the model.
# Weighted cone comparisons
# Project directly from the model.
# Representations by universal elements
# Project directly from the model.
# Limits in categories of elements
# Project directly from the model.
# Coproducts indexed by a sum
# Project directly from the model.
# Images of zero morphisms
# Project directly from the model.
# Kernel pairs
# Project directly from the model.
# Combining disjoint families
# Project directly from the model.
# Diagrams from two cones
# Project directly from the model.
# Binary bicone isomorphisms
# Project directly from the model.
# Extremal objects in slices
# Project directly from the model.
# Pointwise extremal objects
# Project directly from the model.
# Exact functors
# Project directly from the model.
# Connected colimits
# Project directly from the model.
# Sections of type-valued diagrams
# Project directly from the model.
# Actions as diagrams
# Project directly from the model.
# Products partitioned by a predicate
# Project directly from the model.
# Extending a finite family
# Project directly from the model.
# Wide pullbacks over terminal objects
# Project directly from the model.
# Products of finite types
# Project directly from the model.
# Top and bottom in preorders
# Project directly from the model.
# Mapping to a limit and from a colimit
# Project directly from the model.
# Fiberwise colimit maps
# Project directly from the model.
# Colimits over the Grothendieck construction
# Project directly from the model.
# Rebuilding a cowedge
# Project directly from the model.
# Isomorphisms of wedges
# Project directly from the model.
# Ends and coends in types
# Project directly from the model.
# Reflexive coforks
# Project directly from the model.
# Images of functions
# Project directly from the model.
# Split pairs
# Project directly from the model.
# Split pairs
# Project directly from the model.
# Products and coproducts with zero
# Project directly from the model.
# Products with initial objects
# Project directly from the model.
# Strict initial and terminal objects
# Project directly from the model.
# Comparison with chosen objects
# Project directly from the model.
# Corepresentable colimits
# Project directly from the model.
# Components of representable sections
# Project directly from the model.
# Representable sections
# Project directly from the model.
# Pullbacks of types
# Project directly from the model.
# Universal constructions in types
# Project directly from the model.
# Universal constructions in types
# Project directly from the model.
# Extremal types
# Project directly from the model.
# Terminal types
# Project directly from the model.
# Weak kernels and equalizers
# Project directly from the model.
# Weak equalizer factorizations
# Project directly from the model.
# Pointwise coproduct injections
# Project directly from the model.
# Pointwise products and sums
# Project directly from the model.
# Constructing weak pullback cones
# Project directly from the model.
# Lifting to a weak pullback
# Project directly from the model.
# Weak limit lifts
# Project directly from the model.
# Retracts of weak limits
# Project directly from the model.
# Colimits along final functors
# Project directly from the model.
# Precomposition of type-valued functors
# Project directly from the model.
# Universal cocones of types
# Project directly from the model.
# Cocones of types
# Project directly from the model.
# Lifting universal diagrams
# Project directly from the model.
# Lifting universal diagrams
# Project directly from the model.
# Lifting universal diagrams
# Project directly from the model.
# Representable colimits
# Project directly from the model.
# Representable colimits
# Project directly from the model.
# Representable colimits
# Project directly from the model.
# Representable colimits
# Project directly from the model.
# Recovering binary universal properties
# Project directly from the model.
# Recovering binary universal properties
# Project directly from the model.
# Constructing binary products and coproducts
# Project directly from the model.
# Splitting Cech faces
# Project directly from the model.
# Powers of formal coproducts
# Project directly from the model.
# Yoneda functors for formal coproducts
# Project directly from the model.
# Evaluation on formal coproducts
# Project directly from the model.
# Formal coproduct cofans
# Project directly from the model.
# Arrows of formal coproducts
# Project directly from the model.
# Preserved multiforks
# Project directly from the model.
# Mapping multiforks
# Project directly from the model.
# Testing with representables
# Project directly from the model.
# Mapping universal squares
# Project directly from the model.
# Preservation of extremal objects
# Project directly from the model.
# Mapping empty diagrams
# Project directly from the model.
# Preserving presentations
# Project directly from the model.
# Replacing the diagram
# Project directly from the model.
# Canonical presentations
# Project directly from the model.
# Singleton presentations
# Project directly from the model.
# Structured arrow diagrams
# Project directly from the model.
# Cones from structured arrows
# Project directly from the model.
# Lifting cones
# Project directly from the model.
# Universal objects in cone categories
# Project directly from the model.
# Diagrams of structured arrows
# Project directly from the model.
# Continuity at a limit stage
# Project directly from the model.
# Presenting transfinite compositions
# Project directly from the model.
# Segments of transfinite compositions
# Project directly from the model.
# Finite chain endpoints
# Project directly from the model.
# Zero arrows
# Project directly from the model.
# Isomorphic arrows
# Project directly from the model.
# Bicone comparisons
# Project directly from the model.
# Bicone forgetful functors
# Project directly from the model.
# Bicone reindexing
# Project directly from the model.
# Commutative squares over disjoint summands
# Project directly from the model.
# Intersections of distinct summands
# Project directly from the model.
# Intersections of binary summands
# Project directly from the model.
# Changes of universe for wide diagrams
# Project directly from the model.
# Presentations of wide pullbacks
# Project directly from the model.
# Ordered presentations of multicoforks
# Project directly from the model.
# Pushouts as multicoforks
# Project directly from the model.
# Equivalences of multiforks
# Project directly from the model.
# Presenting multicoforks
# Project directly from the model.
# Presenting multiforks
# Project directly from the model.
# Coforks of effective epimorphisms
# Project directly from the model.
# Regular epimorphisms in pushout squares
# Project directly from the model.
# Regular monomorphisms in pullback squares
# Project directly from the model.
# Zero objects and initial objects
# Project directly from the model.
# Zero objects and terminal objects
# Project directly from the model.
# Comparisons of image maps
# Project directly from the model.
# Compositions of image maps
# Project directly from the model.
# Transporting image factorizations
# Project directly from the model.
# Universal arrows from an image
# Project directly from the model.
# Commutative squares in opposite categories
# Project directly from the model.
# Pushouts in opposite categories
# Project directly from the model.
# Pullbacks in opposite categories
# Project directly from the model.
# Splitting equalizer maps
# Project directly from the model.
# Universal arrows for parallel families
# Project directly from the model.
# Maps between cotridents
# Project directly from the model.
# Maps between tridents
# Project directly from the model.
# Wide coequalizer diagrams
# Project directly from the model.
# Wide equalizer diagrams
# Project directly from the model.
# Families of coproducts
# Project directly from the model.
# Recognizing coproduct diagrams
# Project directly from the model.
# Recognizing product diagrams
# Project directly from the model.
# Isomorphisms of cofans
# Project directly from the model.
# Isomorphisms of fans
# Project directly from the model.
# Reindexing coproducts
# Project directly from the model.
# Reindexing products
# Project directly from the model.
# Reassociating three products
# Project directly from the model.
# Universal arrows from a coproduct
# Project directly from the model.
# Universal arrows into a product
# Project directly from the model.
# Isomorphisms of binary cofans
# Project directly from the model.
# Isomorphisms of binary fans
# Project directly from the model.
# The Leibniz adjunction
# Project directly from the model.
# Pushout maps under arrow isomorphisms
# Project directly from the model.
# Pullback maps under arrow isomorphisms
# Project directly from the model.
# Isomorphisms of categorical cospans
# Project directly from the model.
# Pushout pasting laws
# Project directly from the model.
# Pullback pasting laws
# Project directly from the model.
# Epimorphisms and pushouts
# Project directly from the model.
# Monomorphisms and pullbacks
# Project directly from the model.
# Legs of cones associated to squares
# Project directly from the model.
# Reconstructing pushout descents
# Project directly from the model.
# Reconstructing pullback lifts
# Project directly from the model.
# Reversing the legs of a pushout cocone
# Project directly from the model.
# Reversing the legs of a pullback cone
# Project directly from the model.
# Initial constant functors
# Project directly from the model.
# Universal arrows in preorders
# Project directly from the model.
# Limits and colimits of empty diagrams
# Project directly from the model.
# Initial objects and opposite categories
# Project directly from the model.
# Terminal objects and opposite categories
# Project directly from the model.
# Initial and terminal objects
# Project directly from the model.
# Invariant submodules and the group algebra
# Project directly from the model.
# Complementary indices under parity recursion
# Project directly from the model.
# Valuation ideals of rational function fields
# Project directly from the model.
# Value groups of local fields
# Project directly from the model.
# The Fibonacci recurrence
# Project directly from the model.
# Arithmetic functions and sums
# Project directly from the model.
# Primitive additive characters
# Project directly from the model.
# Evaluation of quadratic integers
# Project directly from the model.
# Polynomial functions on natural numbers
# Project directly from the model.
# The nerve of a group action
# Project directly from the model.
# The connecting map in Tate cohomology
# Project directly from the model.
# Augmentations of free resolutions
# Project directly from the model.
# Maps in the standard and bar resolutions
# Project directly from the model.
# Restriction and projective resolutions
# Project directly from the model.
# First homology with trivial action
# Project directly from the model.
# Low degree cycles
# Project directly from the model.
# Cycles in exact sequences
# Project directly from the model.
# Group homology and projective resolutions
# Project directly from the model.
# Cocycles from a short exact sequence
# Project directly from the model.
# Coboundaries as cocycles
# Project directly from the model.
# Multiplicative cocycles and coboundaries
# Project directly from the model.
# Additive cocycles and coboundaries
# Project directly from the model.
# Group cohomology and resolutions
# Project directly from the model.
# Coinvariants for cyclic groups
# Project directly from the model.
# Maps of continuous cohomology
# Project directly from the model.
# Continuous cohomology in degree zero
# Project directly from the model.
# Classes of continuous cocycles
# Project directly from the model.
# Differentials in the continuous resolution
# Project directly from the model.
# Coinduction on topological representations
# Project directly from the model.
# Invariant vectors and restriction
# Project directly from the model.
# Actions on topological modules
# Project directly from the model.
# Maps of topological representations
# Project directly from the model.
# Models of continuous coinduction
# Project directly from the model.
# Restricting continuous functions
# Project directly from the model.
# Translations of continuous functions
# Project directly from the model.
# Equivalences of continuous representations
# Project directly from the model.
# Continuous intertwining maps
# Project directly from the model.
# Continuous linear actions
# Project directly from the model.
# Conjugation on the group algebra
# Project directly from the model.
# Linearizations of group actions
# Project directly from the model.
# Maps from the regular representation
# Project directly from the model.
# Translations on function spaces
# Project directly from the model.
# Reconstructing a finite group
# Project directly from the model.
# Adjunctions at finite index
# Project directly from the model.
# Induction at finite index
# Project directly from the model.
# Restriction and coinduction
# Project directly from the model.
# Coinduction of morphisms
# Project directly from the model.
# Two descriptions of coinduction
# Project directly from the model.
# Induction along a group homomorphism
# Project directly from the model.
# Dual tensors and linear maps
# Project directly from the model.
# Finite representation morphisms
# Project directly from the model.
# The norm on representations
# Project directly from the model.
# Representations of group sets
# Project directly from the model.
# Distribution over indexed families
# Project directly from the model.
# The equivalence with group algebra modules
# Project directly from the model.
# Diagonal and free representations
# Project directly from the model.
# Tensor hom adjunction for representations
# Project directly from the model.
# Restriction from quotient actions
# Project directly from the model.
# Regular and free generators
# Project directly from the model.
# Actions of algebra automorphisms
# Project directly from the model.
# Natural maps of stable submodules
# Project directly from the model.
# Actions on coinvariants and their kernel
# Project directly from the model.
# Invariants in the category of representations
# Project directly from the model.
# Coinvariant tensor coordinates
# Project directly from the model.
# Fixed maps between representations
# Project directly from the model.
# Morphisms of representations
# Project directly from the model.
# The averaging element of a finite group
# Project directly from the model.
# Invariant elements of a hom space
# Project directly from the model.
# Restriction to subgroup invariants
# Project directly from the model.
# Coinvariants after tensoring with the regular representation
# Project directly from the model.
# Finitely supported families of coinvariants
# Project directly from the model.
# Coinvariants under a normal subgroup
# Project directly from the model.
# Equivariant linear maps and equivalences
# Project directly from the model.
# Equivalences from intertwining maps
# Project directly from the model.
# Intertwiners from central elements
# Project directly from the model.
# Products and compositions of intertwiners
# Project directly from the model.
# Addition of intertwining operators
# Project directly from the model.
# Intertwiners and module maps
# Project directly from the model.
# Tensoring the regular representation
# Project directly from the model.
# Tensor products of finitely supported representations
# Project directly from the model.
# Intertwining maps out of a free representation
# Project directly from the model.
# Direct sums of representations
# Project directly from the model.
# Submodules and restricted representations
# Project directly from the model.
# Order correspondences for subrepresentations
# Project directly from the model.
# Actions factoring through quotient groups
# Project directly from the model.
# Invertible operators from a group action
# Project directly from the model.
# Free representations and their coordinates
# Project directly from the model.
# Subrepresentations and quotient representations
# Project directly from the model.
# Integral closures over a ring of integers
# Project directly from the model.
# Path invariant functions on connected components
# Project directly from the model.
# Symmetric labeling of edges
# Project directly from the model.
# Neighbors under graph embeddings
# Project directly from the model.
# Unit distance realizations of subgraphs
# Project directly from the model.
# Maps between complete graphs
# Project directly from the model.
# Diagonal adeles and the rational infinite place
# Project directly from the model.
# Torsion orbits in the fundamental cone
# Project directly from the model.
# Representations of integral points
# Project directly from the model.
# Admissibility over finite fields
# Project directly from the model.
# Subgroups and intermediate fields of cyclotomic extensions
# Project directly from the model.
# Values of the cyclotomic character
# Project directly from the model.
# Galois groups of cyclotomic polynomials
# Project directly from the model.
# Power bases of cyclotomic extensions
# Project directly from the model.
# Integral bases of cyclotomic fields of prime power order
# Project directly from the model.
# Integral bases of cyclotomic fields
# Project directly from the model.
# Finite approximation in a number field
# Project directly from the model.
# Powers of a quadratic unit
# Project directly from the model.
# Quadratic units of the Lucas sequence
# Project directly from the model.
# Real fundamental units of CM fields
# Project directly from the model.
# Norms on rings of integers
# Project directly from the model.
# Integral points and the exponential chart
# Project directly from the model.
# Reduction of torsion units
# Project directly from the model.
# Residue fields from lifted factors
# Project directly from the model.
# Reduction of a monogenic order at a prime
# Project directly from the model.
# Matrix modules and Morita equivalence
# Project directly from the model.
# Differentials of a split square zero extension
# Project directly from the model.
# Cotangent homology of formally smooth presentations
# Project directly from the model.
# Cotangent maps in smooth presentations
# Project directly from the model.
# Rational representations of sums
# Project directly from the model.
# Multiplicity in finite factorizations
# Project directly from the model.
# Independence of polynomial lifts
# Project directly from the model.
# Addition under Fontaine maps
# Project directly from the model.
# Extension of fractional ideals
# Project directly from the model.
# Replacing an ideal carrier
# Project directly from the model.
# Recognizing bases of powers
# Project directly from the model.
# Generator images for a power basis
# Project directly from the model.
# Tensor products with principal quotients
# Project directly from the model.
# Recovering isotypic components
# Project directly from the model.
# Images of ideals under surjections
# Project directly from the model.
# Closure of nonunital substructures
# Project directly from the model.
# Relative Picard classes
# Project directly from the model.
# Integral representatives of ideal classes
# Project directly from the model.
# Presentations of the ideal class group
# Project directly from the model.
# Artinian rings and residue products
# Project directly from the model.
# Conjugation and places in CM fields
# Project directly from the model.
# Bounds in the unit theorem
# Project directly from the model.
# Parameter sets for the fundamental cone
# Project directly from the model.
# Coordinates in the fundamental cone
# Project directly from the model.
# Exponential maps of the fundamental cone
# Project directly from the model.
# Ideal points in the fundamental cone
# Project directly from the model.
# The mixed change of basis
# Project directly from the model.
# Differentiating inverse polar coordinates
# Project directly from the model.
# Convex bodies at the infinite places
# Project directly from the model.
# Norms and signs of mixed coordinates
# Project directly from the model.
# Logarithms of mixed products
# Project directly from the model.
# Polar coordinate charts
# Project directly from the model.
# Linear maps to the mixed space
# Project directly from the model.
# Real coordinates of mixed embeddings
# Project directly from the model.
# Units of maximal rank
# Project directly from the model.
# Logarithmic embeddings of units
# Project directly from the model.
# Coordinates on the unit lattice
# Project directly from the model.
# Bases of fractional ideals
# Project directly from the model.
# Bases of archimedean embedding spaces
# Project directly from the model.
# Infinite places and embeddings
# Project directly from the model.
# Extensions at complex places
# Project directly from the model.
# Extensions at real places
# Project directly from the model.
# Completions at infinite places
# Project directly from the model.
# Principal ideles and archimedean coordinates
# Project directly from the model.
# Products from finite places
# Project directly from the model.
# Products from infinite places
# Project directly from the model.
# Coordinates and integral closures
# Project directly from the model.
# Functions with integral values
# Project directly from the model.
# Algebra maps on rings of integers
# Project directly from the model.
# Field maps on rings of integers
# Project directly from the model.
# The Serre derivative and the functional equation
# Project directly from the model.
# Eisenstein series and their values
# Project directly from the model.
# Cosets and cusp orbits
# Project directly from the model.
# Transport along equal weights
# Project directly from the model.
# Fourier expansions and cusp forms
# Project directly from the model.
# Norms and traces at finite level
# Project directly from the model.
# Translation of forms on the upper half plane
# Project directly from the model.
# Finite products of slash invariant forms
# Project directly from the model.
# Finite products of modular forms
# Project directly from the model.
# Replacing representatives of modular forms
# Project directly from the model.
# Values of forms of weight zero
# Project directly from the model.
# The modular discriminant and its products
# Project directly from the model.
# Cusp forms of level one
# Project directly from the model.
# Products of integral elements
# Project directly from the model.
# Compatible residues of integral sequences
# Project directly from the model.
# Reduction modulo prime powers
# Project directly from the model.
# Parameters of continuous additive characters
# Project directly from the model.
# Mahler expansions
# Project directly from the model.
# Rational Cauchy representatives for p-adic numbers
# Project directly from the model.
# Operations on additive and multiplicative valuations
# Project directly from the model.
# p-adic numbers in local coordinates
# Project directly from the model.
# Units and valuations of p-adic integers
# Project directly from the model.
# Completions of the rationals at height one primes
# Project directly from the model.
# Prime ideals of the integers and rational completions
# Project directly from the model.
# Valued completions and p-adic numbers
# Project directly from the model.
# Odd and even Hurwitz transform symmetries
# Project directly from the model.
# Corrected Mellin transforms and inversion
# Project directly from the model.
# Euler products of arithmetic functions
# Project directly from the model.
# Prime products and coefficients at powers
# Project directly from the model.
# Values of the zeta and logarithm arithmetic functions
# Project directly from the model.
# Extending the values of arithmetic functions
# Project directly from the model.
# Pointwise operations on arithmetic functions
# Project directly from the model.
# Order of divisor classes under a divisibility equivalence
# Project directly from the model.
# Polynomial representatives of elements in a presentation
# Project directly from the model.
# Units in rings of integers with allowed poles
# Project directly from the model.
# Arithmetic Frobenius at a prime
# Project directly from the model.
# The universal homomorphism from a ring of fractions
# Project directly from the model.
# Integer multiples and inverses in Ore localizations
# Project directly from the model.
# Height one primes over a maximal ideal
# Project directly from the model.
# Monic factorizations and their universal presentation
# Project directly from the model.
# Presentations of localizations and finite split algebras
# Project directly from the model.
# Power bases of monogenic algebras over fields
# Project directly from the model.
# Successive quotients by a finite list
# Project directly from the model.
# Degrees of Chebyshev polynomials
# Project directly from the model.
# Generic polynomials and points of affine space
# Project directly from the model.
# Group-like elements and the counit
# Project directly from the model.
# Symmetric polynomials indexed by partitions
# Project directly from the model.
# Bialgebra maps of additive group algebras
# Project directly from the model.
# Jacobson radicals of two-sided ideals
# Project directly from the model.
# Fully invariant submodules and isotypic components
# Project directly from the model.
# Flat homomorphisms and ranks at prime ideals
# Project directly from the model.
# Algebras generated by one integral element
# Project directly from the model.
# Coordinates from algebraically independent families
# Project directly from the model.
# Fractional ideals in a field of fractions
# Project directly from the model.
# Linear descriptions of fractional ideals
# Project directly from the model.
# Products of ideals and their images
# Project directly from the model.
# Module representatives of Picard classes
# Project directly from the model.
# Decomposition by orthogonal idempotents
# Project directly from the model.
# Evaluation of indexed tensor products
# Project directly from the model.
# Products of pure tensors in indexed algebra families
# Project directly from the model.
# Residues and coefficient neighborhoods of power series
# Project directly from the model.
# Completion at the ideal of variables
# Project directly from the model.
# Restrictions of formal groups to the coordinate axes
# Project directly from the model.
# Prime and maximal ideals of Artinian rings
# Project directly from the model.
# Filtrations and submodules of polynomial modules
# Project directly from the model.
# Universal relations of the divided power algebra
# Project directly from the model.
# Extending a map into a divided power ideal
# Project directly from the model.
# Valuations on residue rings and pretilts
# Project directly from the model.
# Multiplication and reduction of untilts
# Project directly from the model.
# Teichmüller representatives and their approximations
# Project directly from the model.
# Multiplicative maps of perfections
# Project directly from the model.
# Canonical maps of perfect rings
# Project directly from the model.
# Differentiating coefficients of polynomials
# Project directly from the model.
# Closure of nonunital subrings and subsemirings
# Project directly from the model.
# Presentations of finitely generated modules
# Project directly from the model.
# Factor multisets in a unique factorization domain
# Project directly from the model.
# Units of equivalences of module categories
# Project directly from the model.
# Constructing involutions on rings
# Project directly from the model.
# Pointwise arithmetic of polynomial laws
# Project directly from the model.
# Evaluation of polynomial laws on tensor products
# Project directly from the model.
# Tensor products modulo a scalar
# Project directly from the model.
# Maps between modules modulo a scalar
# Project directly from the model.
# Comparison of power basis generators
# Project directly from the model.
# Generators under maps of power bases
# Project directly from the model.
# Restriction of variables and passage to the commutative quotient
# Project directly from the model.
# Variable maps and polynomial presentations
# Project directly from the model.
# Free rings on zero or one generator
# Project directly from the model.
# Ideal maps and quotient congruences
# Project directly from the model.
# Associates and principal ideals
# Project directly from the model.
# Functoriality and base change of cotangent modules
# Project directly from the model.
# Cotangent classes in the quotient by the square
# Project directly from the model.
# The canonical map into the equalizer of a pushout
# Project directly from the model.
# Modules and tensor products as directed limits
# Project directly from the model.
# Products and tensor products of additive monoid algebras
# Project directly from the model.
# Products and tensor products of monoid algebras
# Project directly from the model.
# Tensor products of additive monoid algebras
# Project directly from the model.
# Tensor products of monoid algebras
# Project directly from the model.
# Comparison of uniform completions of rational functions
# Project directly from the model.
# Leading terms and power series coefficients
# Project directly from the model.
# Integral elements in the Laurent series field
# Project directly from the model.
# Laurent series and the completed rational function field
# Project directly from the model.
# Conormal retractions and algebra sections
# Project directly from the model.
# Sections from retractions of the conormal map
# Project directly from the model.
# Differentials modulo the square of a kernel
# Project directly from the model.
# Infinitesimal models of formally smooth presentations
# Project directly from the model.
# Complementary variables and localization
# Project directly from the model.
# Coordinates for submersive presentations
# Project directly from the model.
# Generators and scalar extension of monic presentations
# Project directly from the model.
# Generators in integral algebra presentations
# Project directly from the model.
# Minimal polynomial models of primitive field extensions
# Project directly from the model.
# The generator under transport of a simple algebra
# Project directly from the model.
# Coordinates in a monic polynomial presentation
# Project directly from the model.
# Representatives for elements of a simple algebra
# Project directly from the model.
# Polynomial presentations from power bases
# Project directly from the model.
# Reduction of a polynomial quotient modulo an ideal
# Project directly from the model.
# Changing coefficients in polynomial quotients
# Project directly from the model.
# Coefficients and generators of simple algebras
# Project directly from the model.
# Canonical generators in polynomial quotients
# Project directly from the model.
# Differentials under pushout
# Project directly from the model.
# Cotangent spaces of composite presentations
# Project directly from the model.
# Additivity in the Jacobi–Zariski sequence
# Project directly from the model.
# Polynomial differential coordinates
# Project directly from the model.
# Generators and relations for differentials
# Project directly from the model.
# The universal property of differentials
# Project directly from the model.
# Cotangent maps for extensions of algebras
# Project directly from the model.
# Differentials and cotangent homology under base change
# Project directly from the model.
# Finite etale fibers over a separably closed field
# Project directly from the model.
# Finite etale algebras as categorical objects
# Project directly from the model.
# Elements of two-sided ideals
# Project directly from the model.
# Image, preimage and kernel of two-sided ideals
# Project directly from the model.
# Two-sided ideals and congruences
# Project directly from the model.
# Lexicographic coordinates of Archimedean classes
# Project directly from the model.
# Comparing the two-adic equivalence with the canonical maps
# Project directly from the model.
# Local algebra equivalences with and without base localization
# Project directly from the model.
# Evaluating maps on fractions
# Project directly from the model.
# Tensor comparisons for principal localization
# Project directly from the model.
# Evaluation maps and iterated localization
# Project directly from the model.
# Base change and localization
# Project directly from the model.
# Projections of compatible lifts
# Project directly from the model.
# Scalar extension and adic powers
# Project directly from the model.
# Finite products and sums under adic completion
# Project directly from the model.
# Reduction and recovery in adic completions
# Project directly from the model.
# Cauchy sequences and their completion classes
# Project directly from the model.
# Quotients of fractional ideals and prime powers
# Project directly from the model.
# Height one primes in Dedekind domains
# Project directly from the model.
# Global and local maps to finite adeles
# Project directly from the model.
# Comparing value groups of completions
# Project directly from the model.
# Algebraic and uniform structures on adic completions
# Project directly from the model.
# Pulling back divided powers under an injection
# Project directly from the model.
# Factorial identities for canonical divided powers
# Project directly from the model.
# Vanishing of divided powers on nilpotent ideals
# Project directly from the model.
# Recognizing divided power maps on generators
# Project directly from the model.
# Restriction to divided power subideals
# Project directly from the model.
# Divided powers of residue classes
# Project directly from the model.
# Underlying ideals of divided power subideals
# Project directly from the model.
# Transport and exponentials of divided powers
# Project directly from the model.
# Principal open restrictions of homogeneous fractions
# Project directly from the model.
# Changing homogeneous denominators
# Project directly from the model.
# Extending a graded algebra map
# Project directly from the model.
# Cores and hulls of homogeneous ideals
# Project directly from the model.
# Maps between homogeneous components
# Project directly from the model.
# Underlying maps of graded endomorphisms
# Project directly from the model.
# Representatives in homogeneous localizations
# Project directly from the model.
# Tensor product spectra and specialization
# Project directly from the model.
# Pullbacks of constructible subsets of spectra
# Project directly from the model.
# Quotients and zero loci
# Project directly from the model.
# Minimal primes and irreducible components
# Project directly from the model.
# Reconstruction from a discrete spectrum
# Project directly from the model.
# Naturality of products of localizations
# Project directly from the model.
# The order on the prime spectrum and its closed sets
# Project directly from the model.
# Prime and maximal ideals as points
# Project directly from the model.
# Localizing a fiber at a prime
# Project directly from the model.
# Residue fields at polynomial extensions of primes
# Project directly from the model.
# Residue field automorphisms over the base residue field
# Project directly from the model.
# Quotient presentations of algebra fibers
# Project directly from the model.
# Equivalences on residue fields of algebras
# Project directly from the model.
# Residue fields at prime ideals
# Project directly from the model.
# Reduction of endomorphisms of a local algebra
# Project directly from the model.
# Reduction and maps of local rings
# Project directly from the model.
# Images of local subrings
# Project directly from the model.
# Equivalent descriptions of a prime spectrum fiber
# Project directly from the model.
# Frobenius on an isocrystal
# Project directly from the model.
# Frobenius equations over algebraically closed fields
# Project directly from the model.
# Units and the inverse recursion for Witt vectors
# Project directly from the model.
# Reconstructing compatible truncations
# Project directly from the model.
# Ghost components and Frobenius
# Project directly from the model.
# Initial coefficients and shifts of Witt vectors
# Project directly from the model.
# Binary Witt vectors and the two-adic integers
# Project directly from the model.
# Finite coordinates and successive truncation
# Project directly from the model.
# Cardinal bounds on supports
# Project directly from the model.
# Archimedean classes of ordered Hahn series
# Project directly from the model.
# Summing the scalar action of families
# Project directly from the model.
# Coefficients in Hahn expansion families
# Project directly from the model.
# Products and reindexing of summable families
# Project directly from the model.
# Coordinates of summable families
# Project directly from the model.
# Reconstructing an ideal sheaf by coinsertion
# Project directly from the model.
# Power series as Hahn series
# Project directly from the model.
# Equivalent representations of Hahn series
# Project directly from the model.
# Coefficient sections for Hahn series
# Project directly from the model.
# Bundling a uniformizer
# Project directly from the model.
# Integral elements for the fraction field valuation
# Project directly from the model.
# Order embeddings from rank one valuations
# Project directly from the model.
# Values along a valuative extension
# Project directly from the model.
# The additive valuation associated to a prime
# Project directly from the model.
# Stabilizers and residue field actions
# Project directly from the model.
# Comparing integral closures of valuation rings
# Project directly from the model.
# Transport along equivalent valuations
# Project directly from the model.
# Underlying functors and convolution units
# Project directly from the model.
# Evaluation on representatives of the value group
# Project directly from the model.
# Representing a compatible valuation
# Project directly from the model.
# Changing the value monoid of an additive valuation
# Project directly from the model.
# An additive valuation on a quotient
# Project directly from the model.
# Decomposition and inertia at a valuation ring
# Project directly from the model.
# Recognizing valuation subrings
# Project directly from the model.
# Prime ideals and valuation overrings
# Project directly from the model.
# Ordering valuation rings by their unit groups
# Project directly from the model.
# Units of a valuation ring and its residue field
# Project directly from the model.
# Inclusions of valuation rings and their value groups
# Project directly from the model.
# Factoring through a coarser algebra congruence
# Project directly from the model.
# Algebraic isomorphisms from quotient maps
# Project directly from the model.
# Algebra homomorphisms on quotient classes
# Project directly from the model.
# Relations generating ring congruences
# Project directly from the model.
# Iterated quotients and quotient isomorphisms
# Project directly from the model.
# Quotients by inverse image congruences
# Project directly from the model.
# The first isomorphism theorem for ring congruences
# Project directly from the model.
# Ring congruences under opposite multiplication
# Project directly from the model.
# Lifting ring maps to congruence quotients
# Project directly from the model.
# Comultiplication on a cocommutative bialgebra
# Project directly from the model.
# Coalgebra units and quotient maps
# Project directly from the model.
# Pure tensors under coalgebra maps
# Project directly from the model.
# Evaluating coalgebra homomorphisms
# Project directly from the model.
# Underlying maps of coalgebra equivalences
# Project directly from the model.
# Canonical maps of bialgebras
# Project directly from the model.
# Trivial monoids and additive notation
# Project directly from the model.
# Recovering group maps from bialgebra maps
# Project directly from the model.
# Additive monoid algebras as bialgebras
# Project directly from the model.
# Monoid algebras as bialgebras
# Project directly from the model.
# Index sets of coalgebra expansions
# Project directly from the model.
# The unit and multiplication of a bialgebra
# Project directly from the model.
# Extending a bialgebra map by a tensor factor
# Project directly from the model.
# Tensor products of bialgebra maps
# Project directly from the model.
# Maps respecting counit and comultiplication
# Project directly from the model.
# Composition and reconstruction of bialgebra equivalences
# Project directly from the model.
# Underlying maps of bialgebra homomorphisms
# Project directly from the model.
# Forgetting structure on a bialgebra equivalence
# Project directly from the model.
# Reduction and identity change of scalars
# Project directly from the model.
# Evaluation and ideals of affine points
# Project directly from the model.
# Jacobian representatives of curve points
# Project directly from the model.
# Projective representatives of curve points
# Project directly from the model.
# Coordinates on an elliptic Weierstrass curve
# Project directly from the model.
# Coordinates of nonsingular points
# Project directly from the model.
# Affine charts and stalks of a projective spectrum
# Project directly from the model.
# Restriction maps and identity pushforwards
# Project directly from the model.
# Colimits of locally directed open diagrams
# Project directly from the model.
# Nonempty supports under placement
# Project directly from the model.
# Finite ground sets and finite subsets
# Project directly from the model.
# Bounded independence axioms
# Project directly from the model.
# Finitary independence axioms
# Project directly from the model.
# Matroids specified by independence
# Project directly from the model.
# Boolean adjacency and tableau entries
# Project directly from the model.
# Colexicographic order and prefix numberings
# Project directly from the model.
# Lines as combinatorial subspaces
# Project directly from the model.
# Removing a distinguished point from a derangement
# Project directly from the model.
# Complete pairs of vertex sets
# Project directly from the model.
# Component indicators in the Laplacian kernel
# Project directly from the model.
# Relabelling a unit distance embedding
# Project directly from the model.
# Colouring a forest from chosen representatives
# Project directly from the model.
# Path and clique embeddings
# Project directly from the model.
# Sizes of complete equipartite subgraphs
# Project directly from the model.
# Coordinate models of complete multipartite graphs
# Project directly from the model.
# Part sizes in the regularity increment
# Project directly from the model.
# Equitable refinement and witness counts
# Project directly from the model.
# Changing graph regularity thresholds
# Project directly from the model.
# Consistent choices of complementary components
# Project directly from the model.
# Labelled complete graphs
# Project directly from the model.
# Cartesian products and disjoint sums of graphs
# Project directly from the model.
# Maps induced by adjacency submatrices
# Project directly from the model.
# Nonempty walks and vertex inclusions
# Project directly from the model.
# Counting a walk from the terminal edge
# Project directly from the model.
# Counting edges of walks
# Project directly from the model.
# Functions on connected components
# Project directly from the model.
# Restrictions to finite subgraphs
# Project directly from the model.
# Copies of graphs and their subgraphs
# Project directly from the model.
# Vertex sets under pullback and inclusion
# Project directly from the model.
# Walks inside their supporting subgraphs
# Project directly from the model.
# Walks avoiding deleted edges
# Project directly from the model.
# Restrictions to induced subgraphs
# Project directly from the model.
# Relabelling vertices of a simple graph
# Project directly from the model.
# Counting blocks from either end
# Project directly from the model.
# Cutting a Dyck word at a return
# Project directly from the model.
# Relabelling and removing a part
# Project directly from the model.
# Positive parts and their multiplicities
# Project directly from the model.
# Partitions and Young diagrams
# Project directly from the model.
# Splitting lists into consecutive blocks
# Project directly from the model.
# Block lengths and boundary sets
# Project directly from the model.
# Positions in the blocks of a composition
# Project directly from the model.
# Words and paths under a group action
# Project directly from the model.
# Labels around a Schreier graph vertex
# Project directly from the model.
# Quiver maps on formal reverses
# Project directly from the model.
# Incoming and outgoing stars after symmetrization
# Project directly from the model.
# Identities and changes of direction
# Project directly from the model.
# Lifting maps through a change of vertices
# Project directly from the model.
# Shortest paths from a root
# Project directly from the model.
# Lists and weights of composite paths
# Project directly from the model.
# Reversing arrows and paths
# Project directly from the model.
# Stars and paths under quiver maps
# Project directly from the model.
# Words and paths in a one vertex quiver
# Project directly from the model.
# Constructing condensed objects from the equalizer condition
# Project directly from the model.
# Overlap maps in a locally directed diagram
# Project directly from the model.
# Affine pullbacks and convolution
# Project directly from the model.
# Restrictions of glued sections
# Project directly from the model.
# Triple overlaps and basic affine charts
# Project directly from the model.
# Weights in the pushforward of cycles
# Project directly from the model.
# Relative rational maps and their domains
# Project directly from the model.
# Extending maps from a generic point
# Project directly from the model.
# Closed points and irreducible components
# Project directly from the model.
# Orders of products along a prime divisor
# Project directly from the model.
# Schemes and morphisms over a base
# Project directly from the model.
# Existence and uniqueness in the valuative criterion
# Project directly from the model.
# Affine neighborhoods and families of points
# Project directly from the model.
# Closed points over an algebraically closed field
# Project directly from the model.
# Morphisms from spectra of local rings
# Project directly from the model.
# Local limit cones on the comparison charts
# Project directly from the model.
# Comparing maps at a later stage
# Project directly from the model.
# Restricting a limit of schemes to an open
# Project directly from the model.
# Affine fibers and residue fields
# Project directly from the model.
# The points of a scheme fiber
# Project directly from the model.
# Points valued in a field
# Project directly from the model.
# Evaluation of global sections at a point
# Project directly from the model.
# Coordinates over the integers
# Project directly from the model.
# Restricting glued colimits
# Project directly from the model.
# Gluing colimits over affine charts
# Project directly from the model.
# Lifting through an open immersion
# Project directly from the model.
# Open immersions and their images
# Project directly from the model.
# The global sections adjunction
# Project directly from the model.
# Maps between spectra
# Project directly from the model.
# Sections over a pullback of affine opens
# Project directly from the model.
# Local properties of scheme morphisms
# Project directly from the model.
# Objects and arrows of the etale site
# Project directly from the model.
# Factorizations through closed immersions
# Project directly from the model.
# Morphisms from initial schemes
# Project directly from the model.
# Coordinate rings of disjoint unions
# Project directly from the model.
# Points of disjoint unions of schemes
# Project directly from the model.
# Initial and terminal schemes
# Project directly from the model.
# Functions underlying scheme morphisms
# Project directly from the model.
# Canonical maps to sections and stalks
# Project directly from the model.
# Spectra as spaces and sheafed spaces
# Project directly from the model.
# Affine schemes and their structure maps
# Project directly from the model.
# Homeomorphisms induced by scheme isomorphisms
# Project directly from the model.
# Prime inclusion and specialization
# Project directly from the model.
# Maps of localized module sections
# Project directly from the model.
# Stalks and sections of the structure sheaf
# Project directly from the model.
# Local fractions on affine spectra
# Project directly from the model.
# Integral closures and normalization charts
# Project directly from the model.
# Base change and relative normalization
# Project directly from the model.
# Relative normalization
# Project directly from the model.
# Coordinates and change of base
# Project directly from the model.
# Polynomial spectra and affine spaces
# Project directly from the model.
# Inclusions and unions of open subschemes
# Project directly from the model.
# Open immersions and inverse images
# Project directly from the model.
# Stalks and sections after restriction
# Project directly from the model.
# Restricting a scheme morphism twice
# Project directly from the model.
# Restriction of schemes to open subsets
# Project directly from the model.
# Residue fields in a fiber product
# Project directly from the model.
# Recovering points of a fiber product
# Project directly from the model.
# Fiber products and change of base
# Project directly from the model.
# Restricting the diagonal to open charts
# Project directly from the model.
# Projections on overlaps of fiber products
# Project directly from the model.
# Charts on the glued fiber product
# Project directly from the model.
# The projections from a glued fiber product
# Project directly from the model.
# The support of an ideal sheaf
# Project directly from the model.
# Gluing along affine overlaps
# Project directly from the model.
# Inclusions of closed subschemes
# Project directly from the model.
# Affine charts on closed subschemes
# Project directly from the model.
# Recovering an ideal sheaf from affine data
# Project directly from the model.
# Irreducible components of Noetherian schemes
# Project directly from the model.
# The scheme theoretic image
# Project directly from the model.
# Affine neighborhoods and stalks
# Project directly from the model.
# Localization and restriction to principal opens
# Project directly from the model.
# Coordinate rings of affine covers
# Project directly from the model.
# Sections and affine opens
# Project directly from the model.
# Duality on morphisms between affine schemes
# Project directly from the model.
# Affine schemes and their coordinate rings
# Project directly from the model.
# Scheme theoretic images in affine targets
# Project directly from the model.
# Pulling back homogeneous fractions
# Project directly from the model.
# Projective maps from graded maps
# Project directly from the model.
# Sections on the principal projective chart
# Project directly from the model.
# Maps to projective spectra from global sections
# Project directly from the model.
# Prime ideals on a homogeneous chart
# Project directly from the model.
# Local fractions on a projective spectrum
# Project directly from the model.
# Affine diagrams over a base
# Project directly from the model.
# Functoriality for module sheaves
# Project directly from the model.
# Generators of module sheaves
# Project directly from the model.
# Comparing affine module sheaves
# Project directly from the model.
# Modules on affine schemes
# Project directly from the model.
# Actions on sections of a sheaf of modules
# Project directly from the model.
# Modules over open subsets
# Project directly from the model.
# Identity, composition and the structure sheaf
# Project directly from the model.
# Restriction along open immersions
# Project directly from the model.
# Transport along equal scheme maps
# Project directly from the model.
# Underlying maps of sheaves of modules
# Project directly from the model.
# Affine objects and covering families
# Project directly from the model.
# Covering sieves over a base scheme
# Project directly from the model.
# Continuous maps as coefficients
# Project directly from the model.
# Geometric points of etale sites
# Project directly from the model.
# Quasi-compact open coverings
# Project directly from the model.
# Generating topologies on small sites
# Project directly from the model.
# Representing a sheaf by gluing open charts
# Project directly from the model.
# Affine charts and relative gluing
# Project directly from the model.
# Forgetting to schemes over a base
# Project directly from the model.
# Affine comparison for sheaves
# Project directly from the model.
# Affine charts and the colimit scheme
# Project directly from the model.
# The site of affine opens
# Project directly from the model.
# Relative covers and base change
# Project directly from the model.
# Relative covers and base change
# Project directly from the model.
# Covering families and pullback projections
# Project directly from the model.
# Refinement of quasi-compact covers
# Project directly from the model.
# Single object covers by coproducts
# Project directly from the model.
# Affine refinements and base change
# Project directly from the model.
# Changing indices of scheme covers
# Project directly from the model.
# Gluing over a directed affine cover
# Project directly from the model.
# Directed affine covers
# Project directly from the model.
# Affine basis covers of schemes
# Project directly from the model.
# Localization of projective sections
# Project directly from the model.
# Section rings on open subsets of Proj
# Project directly from the model.
# Homogeneous ideals from affine chart points
# Project directly from the model.
# Point maps of a projective chart
# Project directly from the model.
# Germs on the projective spectrum
# Project directly from the model.
# The structure map and intersections of projective charts
# Project directly from the model.
# Affine charts on a projective spectrum
# Project directly from the model.
# Chart overlap conditions
# Project directly from the model.
# Free sheaves on affine schemes
# Project directly from the model.
# Morphisms of module sheaves on affine schemes
# Project directly from the model.
# Reconstructing schemes from open covers
# Project directly from the model.
# Composition with the identity on an irreducible scheme
# Project directly from the model.
# Extending a morphism from a stalk
# Project directly from the model.
# Partial isomorphisms from dense open immersions
# Project directly from the model.
# Representatives and generic points
# Project directly from the model.
# Shrinking the domain of a rational map
# Project directly from the model.
# Representatives of rational maps
# Project directly from the model.
# Representable maps and effective presentations
# Project directly from the model.
# Implication on a finite chain
# Project directly from the model.
# Restriction of fractions on spectra
# Project directly from the model.
# Equality of points in glued schemes
# Project directly from the model.
# Localization of module sheaves on affine schemes
# Project directly from the model.
# Points and open covers of schemes
# Project directly from the model.
# Zariski locality on open covers
# Project directly from the model.
# Dense restrictions of partial isomorphisms
# Project directly from the model.
# Global and partial scheme isomorphisms
# Project directly from the model.
# Partial isomorphisms over a base scheme
# Project directly from the model.
# Small site comparison for light condensed sets
# Project directly from the model.
# Sheaf conditions after forgetting structure
# Project directly from the model.
# Solid condensed abelian groups
# Project directly from the model.
# Locally constant modules and their sections
# Project directly from the model.
# Presheaves extended from finite sets
# Project directly from the model.
# Pullbacks of locally constant sections
# Project directly from the model.
# Gluing along clopen fibers
# Project directly from the model.
# Continuity into discrete spaces
# Project directly from the model.
# The locally constant sheaf adjunction
# Project directly from the model.
# Character subgroups
# Project directly from the model.
# Reduction and multiplication of Dirichlet characters
# Project directly from the model.
# Generator compatibility for standard étale presentations
# Project directly from the model.
# Coordinates on standard étale algebras
# Project directly from the model.
# Ideal filters and neighborhoods
# Project directly from the model.
# Evaluation and transposition of constraint tables
# Project directly from the model.
# Recoloring combinatorial subspaces
# Project directly from the model.
# Membership of irreducible factors
# Project directly from the model.
# Prefixes of finite numberings
# Project directly from the model.
# Parity of integer valued Dirichlet characters
# Project directly from the model.
# Images of a standard étale generator
# Project directly from the model.
# Torsion for ideal filters
# Project directly from the model.
# Minimizers and fractional operations
# Project directly from the model.
# Restriction of valued constraint templates
# Project directly from the model.
# Neutral comparisons and rounding modes
# Project directly from the model.
# Iteration of terminating state transitions
# Project directly from the model.
# Substitution along pair equalities
# Project directly from the model.
# Halving and finite distributivity
# Project directly from the model.
# Reconstruction from a coherent presheaf
# Project directly from the model.
# Extension of coherent sheaves of modules
# Project directly from the model.
# Extension of coherent sheaves of sets
# Project directly from the model.
# Locally constant functions and light condensed objects
# Project directly from the model.
# Locally constant functions and condensed objects
# Project directly from the model.
# Maps from discrete light condensed sets
# Project directly from the model.
# Reconstruction of compactly generated spaces
# Project directly from the model.
# Reconstruction of sequential spaces
# Project directly from the model.
# Internal homs of light condensed modules
# Project directly from the model.
# Restriction and extension of coherent sheaves
# Project directly from the model.
# Representable condensed sets
# Project directly from the model.
# Free condensed abelian groups
# Project directly from the model.
# The light condensed adjunction
# Project directly from the model.
# The condensed adjunction
# Project directly from the model.
# Light profinite spaces
# Project directly from the model.
# Action on a selected coordinate
# Project directly from the model.
# Counting steps from a base integer
# Project directly from the model.
# Terminal and continuing computations
# Project directly from the model.
# Rebuilding well founded trees
# Project directly from the model.
# Classes of related unordered pairs
# Project directly from the model.
# Concentrating a vector at one coordinate
# Project directly from the model.
# Head and tail operations
# Project directly from the model.
# Products and insertion of a new point
# Project directly from the model.
# Mapping occurrences and equivalence classes
# Project directly from the model.
# Changing the index set of a filter base
# Project directly from the model.
# Finite sums in arithmetic and directed unions
# Project directly from the model.
# Bundling models and structure maps
# Project directly from the model.
# Ages of ultrahomogeneous structure tests
# Project directly from the model.
# Realizing an elementary diagram
# Project directly from the model.
# Elementary equivalence and model carriers
# Project directly from the model.
# Variable indices in terms
# Project directly from the model.
# Elementary substructures from witnesses
# Project directly from the model.
# Directed chains of structures
# Project directly from the model.
# Unions of substructures and partial isomorphisms
# Project directly from the model.
# Extending finite partial isomorphisms
# Project directly from the model.
# Adjacency in the language of graphs
# Project directly from the model.
# Cardinality sentences and order symbols
# Project directly from the model.
# Interpreting field axioms
# Project directly from the model.
# Naming parameters in a substructure
# Project directly from the model.
# Embeddings in algebraic languages
# Project directly from the model.
# Closure under operations and finite generation
# Project directly from the model.
# Reducts and expansions along inclusions
# Project directly from the model.
# Changing the names of constants
# Project directly from the model.
# Underlying sets of bundled models
# Project directly from the model.
# Induced structures and graphs of functions
# Project directly from the model.
# Realized types and defining sentences
# Project directly from the model.
# Total isomorphisms and elementary substructures
# Project directly from the model.
# Elementary embeddings and their underlying maps
# Project directly from the model.
# Partial equivalences of structures
# Project directly from the model.
# Images and preimages of substructures
# Project directly from the model.
# Inclusions of substructures
# Project directly from the model.
# Images under language embeddings
# Project directly from the model.
# Ranges and equalizers of homomorphisms
# Project directly from the model.
# Monic polynomial sentences
# Project directly from the model.
# Ring symbols over the rationals
# Project directly from the model.
# Sentences and terms of ordered structures
# Project directly from the model.
# Permuting the variables of a formula
# Project directly from the model.
# Turning variables into constants
# Project directly from the model.
# Transport across equivalent languages
# Project directly from the model.
# Combining free and bound assignments
# Project directly from the model.
# Prenex implications
# Project directly from the model.
# Restricting to the variables that occur
# Project directly from the model.
# Lists of terms and formulas
# Project directly from the model.
# Satisfaction of bounded atomic formulas
# Project directly from the model.
# Satisfaction of atomic formulas
# Project directly from the model.
# Interpreting constants and functions
# Project directly from the model.
# Evaluation after substitution
# Project directly from the model.
# Blocks of first order quantifiers
# Project directly from the model.
# Finite conjunctions and disjunctions
# Project directly from the model.
# Naming free variables by constants
# Project directly from the model.
# Variable assignments under quantification
# Project directly from the model.
# Weakening bounded formulas
# Project directly from the model.
# Lexicographic chains and flags
# Project directly from the model.
# Source of a parallel result
# Project directly from the model.
# Induction along terminating computations
# Project directly from the model.
# Cyclic coordinates of cosets
# Project directly from the model.
# Well founded search and comparison strengths
# Project directly from the model.
# Parts of finite partitions and labeled occurrences
# Project directly from the model.
# Reindexing multisets and finite positions
# Project directly from the model.
# Diagonals under base change
# Project directly from the model.
# Natural subtraction and comparison
# Project directly from the model.
# Extending a finite family by one entry
# Project directly from the model.
# Membership in products of sets
# Project directly from the model.
# Signs and values of floating zeros
# Project directly from the model.
# Search at the root of a binary tree
# Project directly from the model.
# Lattice inclusions into an ordinal sum
# Project directly from the model.
# Splitting a tensor index
# Project directly from the model.
# Partial evaluation of vectors and optional arguments
# Project directly from the model.
# Pullback fibers and entrywise maps
# Project directly from the model.
# Initial values of positive and bounded recursions
# Project directly from the model.
# Elimination on a pair of quotient classes
# Project directly from the model.
# Evaluation on quotient representatives
# Project directly from the model.
# Strong recursion and initial windows
# Project directly from the model.
# Recursive evaluation on finite sets and multisets
# Project directly from the model.
# Corecursion and bisimulation on polynomial trees
# Project directly from the model.
# Coordinate equivalences for supports and function arguments
# Project directly from the model.
# First matches and nonempty recursion
# Project directly from the model.
# Exhaustion and closure identities
# Project directly from the model.
# Relations and functions on a quotient
# Project directly from the model.
# Logarithm adjunctions at exact powers
# Project directly from the model.
# Bounds and specifications for square-factor search
# Project directly from the model.
# Base values of integer recursions
# Project directly from the model.
# Endpoint values in natural number recursions
# Project directly from the model.
# Representatives and finite selection
# Project directly from the model.
# Partial selections and their images
# Project directly from the model.
# Currying families of finite arity
# Project directly from the model.
# Selection from iterated products
# Project directly from the model.
# Adjoining an endpoint by ordered sum
# Project directly from the model.
# Embedding dyadic numbers in the reals
# Project directly from the model.
# Products and families of quotients
# Project directly from the model.
# Root data and depths of finitely branching trees
# Project directly from the model.
# Multiplicities of unordered tuples
# Project directly from the model.
# Rows and columns with varying entry types
# Project directly from the model.
# Diagonal maps and constant bundles
# Project directly from the model.
# Reindexing open bases and taking neighborhoods
# Project directly from the model.
# Unions of principal filter bases
# Project directly from the model.
# Changing the index of a filter basis
# Project directly from the model.
# Images and intersections of filter bases
# Project directly from the model.
# Reassociation of array dimensions
# Project directly from the model.
# Transporting exponent vectors
# Project directly from the model.
# Separating distinguished coordinates
# Project directly from the model.
# Splitting off a new coordinate
# Project directly from the model.
# Extension of coordinate selections
# Project directly from the model.
# Coordinates of finite products
# Project directly from the model.
# Distinguished entries in symmetric tuples
# Project directly from the model.
# Membership and multiplicities in symmetric powers
# Project directly from the model.
# Pairing lists of unequal lengths
# Project directly from the model.
# Partial and dependent vector operations
# Project directly from the model.
# Descent from the Day tensor unit
# Project directly from the model.
# Braiding on the universal components
# Project directly from the model.
# Corepresenting isomorphisms of Day convolution
# Project directly from the model.
# Universal maps for Day convolution
# Project directly from the model.
# Unit and tensor comparisons for Day convolution
# Project directly from the model.
# Right-end recursion on vectors
# Project directly from the model.
# Head sums for singleton vectors
# Project directly from the model.
# Accumulating maps of vectors
# Project directly from the model.
# Vector operations and their lists
# Project directly from the model.
# Natural subtraction and tree representations
# Project directly from the model.
# Finite case analysis and remapping
# Project directly from the model.
# Extensions of finite indices
# Project directly from the model.
# Optional indices and finite supports
# Project directly from the model.
# Lists as well-founded trees and unordered pairs
# Project directly from the model.
# Finite coordinates and residues
# Project directly from the model.
# Binary machine encoding
# Project directly from the model.
# Tape updates and termination
# Project directly from the model.
# Search domains and terminal states
# Project directly from the model.
# Ordinal representatives and well-foundedness
# Project directly from the model.
# Comparison and arithmetic of normal ordinal notations
# Project directly from the model.
# Initial segments and ordinal adjunctions
# Project directly from the model.
# Separation, hereditary properties and choice
# Project directly from the model.
# Occurrences and exclusions of binary patterns
# Project directly from the model.
# Translations of degree one lifts
# Project directly from the model.
# Real numbers and Cauchy representatives
# Project directly from the model.
# Words in Hamming space
# Project directly from the model.
# Products and sums of two pointed types
# Project directly from the model.
# Reducts of Boolean algebras
# Project directly from the model.
# The order type of the natural numbers
# Project directly from the model.
# Comparison witnesses for well orders
# Project directly from the model.
# Counting steps from either end
# Project directly from the model.
# Cocones of a lattice diagram
# Project directly from the model.
# Local choices of top and bottom
# Project directly from the model.
# Case analysis on order extensions
# Project directly from the model.
# Well founded recursion on pairs
# Project directly from the model.
# Recursion on well founded orders
# Project directly from the model.
# Lengths and upper bounds of chains
# Project directly from the model.
# Subtrees of a rooted tree
# Project directly from the model.
# Flags and principal lower sets
# Project directly from the model.
# Values read from an ideal of partial isomorphisms
# Project directly from the model.
# Choices in frame and lattice insertions
# Project directly from the model.
# Complementary order ideals and filters
# Project directly from the model.
# Meeting countably many cofinal sets
# Project directly from the model.
# Actions on nonempty finite chains
# Project directly from the model.
# Birkhoff representations of finite lattices
# Project directly from the model.
# Recovering points after adjoining bounds
# Project directly from the model.
# Images and pullbacks of relations
# Project directly from the model.
# Recovering filters and kernels
# Project directly from the model.
# Choice maps for closed subsets
# Project directly from the model.
# Duality of insertions and coinsertions
# Project directly from the model.
# Choice maps of insertions and coinsertions
# Project directly from the model.
# Compatible splittings on initial intervals
# Project directly from the model.
# Equivalences at an inverse limit
# Project directly from the model.
# Splitting sections at an index
# Project directly from the model.
# Compatible operations on a direct limit
# Project directly from the model.
# Proper and surjective initial segments
# Project directly from the model.
# Inclusions of lower intervals
# Project directly from the model.
# Initial segments of well orders
# Project directly from the model.
# Composition through principal segments
# Project directly from the model.
# Principal segments and their ranges
# Project directly from the model.
# Identity and composition of initial segments
# Project directly from the model.
# Lists and insertion in relation series
# Project directly from the model.
# Lengths of segments of relation series
# Project directly from the model.
# Suprema of increasing sequences
# Project directly from the model.
# Continuous maps with partial values
# Project directly from the model.
# Evaluation of continuous maps
# Project directly from the model.
# Coordinates of increasing chains
# Project directly from the model.
# Order in a Booleanisation
# Project directly from the model.
# Uniqueness of covering blocks
# Project directly from the model.
# Constructing finite partitions
# Project directly from the model.
# Refinement and transport of blocks
# Project directly from the model.
# Extending and restricting finite partitions
# Project directly from the model.
# Elements and blocks in finite partitions
# Project directly from the model.
# Filter generation and kernels
# Project directly from the model.
# Arithmetic of the germ map
# Project directly from the model.
# Transport of germs along filters
# Project directly from the model.
# Transport of relation homomorphisms
# Project directly from the model.
# Maps into sublattices
# Project directly from the model.
# Complete sublattices and inverse images
# Project directly from the model.
# Equivalences and homology of complexes
# Project directly from the model.
# Connected complexes and iterated cones
# Project directly from the model.
# Identity composition and rebundling
# Project directly from the model.
# Underlying bounded lattices
# Project directly from the model.
# Triangle identities for free order constructions
# Project directly from the model.
# Filtered colimits of order embeddings
# Project directly from the model.
# Products and equalizers of countably complete orders
# Project directly from the model.
# Order embeddings and directed unions
# Project directly from the model.
# Functoriality for ordered structures
# Project directly from the model.
# Natural comparisons for order duality
# Project directly from the model.
# Pointwise composition of homomorphisms
# Project directly from the model.
# Pointwise composition of homomorphisms
# Project directly from the model.
# Pointwise composition of homomorphisms
# Project directly from the model.
# Order isomorphisms in concrete categories
# Project directly from the model.
# Order isomorphisms in concrete categories
# Project directly from the model.
# Order isomorphisms in concrete categories
# Project directly from the model.
# Order isomorphisms in concrete categories
# Project directly from the model.
# Order isomorphisms in concrete categories
# Project directly from the model.
# Interpreting maps of ordered sets
# Project directly from the model.
# Forgetting order structure
# Project directly from the model.
# Forgetting order structure
# Project directly from the model.
# Inclusions of bounded sublattices
# Project directly from the model.
# Adjunction of direct and inverse images
# Project directly from the model.
# Projections and bounds on products
# Project directly from the model.
# Extension by new bounds
# Project directly from the model.
# Extension by new bounds
# Project directly from the model.
# Identity composition and rebundling
# Project directly from the model.
# Identity composition and rebundling
# Project directly from the model.
# Identity composition and rebundling
# Project directly from the model.
# Order duals of finite meet preserving self maps
# Project directly from the model.
# Order duals of meet preserving self maps
# Project directly from the model.
# Order duals of complete meet preserving self maps
# Project directly from the model.
# Order duals of top preserving self maps
# Project directly from the model.
# Differentials of the tensor unit
# Project directly from the model.
# Linearity of the Ext adjunction
# Project directly from the model.
# Pullbacks and their short complexes
# Project directly from the model.
# Naturality of homology projections and inclusions
# Project directly from the model.
# Shift comparisons for cochain bifunctors
# Project directly from the model.
# Triangles from homotopy commutative squares
# Project directly from the model.
# Connecting maps in homology and Ext
# Project directly from the model.
# Localizers for complexes of injectives
# Project directly from the model.
# Reassociation of iterated total complexes
# Project directly from the model.
# Bifunctors on complexes
# Project directly from the model.
# Associativity of complex tensor products
# Project directly from the model.
# The tensor unit of complexes
# Project directly from the model.
# Homology after localization
# Project directly from the model.
# Degree laws for spectral sequences and ideal powers
# Project directly from the model.
# Connecting maps and exact sequences
# Project directly from the model.
# Factorization through an injective kernel
# Project directly from the model.
# Canonical arrows of homology
# Project directly from the model.
# Reversing integer degrees
# Project directly from the model.
# The differential of a homotopy
# Project directly from the model.
# Cokernels and kernels in exact sequences
# Project directly from the model.
# Projection of a cylinder of complexes
# Project directly from the model.
# Maps between homotopy cofibers
# Project directly from the model.
# Mapping out of two-term complexes
# Project directly from the model.
# Morphisms of triangles from short exact sequences
# Project directly from the model.
# Recovering complexes after augmentation
# Project directly from the model.
# Concentration and composition of functors
# Project directly from the model.
# Components of maps to and from concentrated complexes
# Project directly from the model.
# Homotopy resolutions under isomorphism
# Project directly from the model.
# Projection across complementary truncations
# Project directly from the model.
# Extending and restricting complex maps
# Project directly from the model.
# Complementary embeddings of complex shapes
# Project directly from the model.
# Additivity of extension groups
# Project directly from the model.
# Factoring homology through the derived category
# Project directly from the model.
# Compatibility of cochain shifts
# Project directly from the model.
# Cones of composable maps
# Project directly from the model.
# Connecting maps of degreewise split sequences
# Project directly from the model.
# Mapping cones under additive functors
# Project directly from the model.
# Mapping cone triangles of cochain maps
# Project directly from the model.
# Shifting and rotating mapping cones
# Project directly from the model.
# Evaluation of a shifted cochain complex
# Project directly from the model.
# Terms at the boundary of truncation
# Project directly from the model.
# Specifying a cochain map by its components
# Project directly from the model.
# Complexes from successive differentials
# Project directly from the model.
# Constructing complexes one term at a time
# Project directly from the model.
# Components of maps of complexes
# Project directly from the model.
# Equivalences and functors on complexes
# Project directly from the model.
# Augmentation and truncation in degree zero
# Project directly from the model.
# Euler characteristics with finite support
# Project directly from the model.
# Limits and colimits of complexes
# Project directly from the model.
# Complexes with alternating differentials
# Project directly from the model.
# A complex supported in one degree
# Project directly from the model.
# Degree zero of a cochain complex
# Project directly from the model.
# Reversing short complexes
# Project directly from the model.
# Componentwise colimits of short complexes
# Project directly from the model.
# Componentwise limits of short complexes
# Project directly from the model.
# Natural comparisons for functors preserving homology
# Project directly from the model.
# Induced maps to and from homology
# Project directly from the model.
# Lifting and descent in exact complexes
# Project directly from the model.
# Values of the cycle and short complex functors
# Project directly from the model.
# Cycles and homology at a vanishing differential
# Project directly from the model.
# Maps through cycles and quotients by boundaries
# Project directly from the model.
# Computing homology from three adjacent terms
# Project directly from the model.
# Interchanging the two directions of a total complex
# Project directly from the model.
# Degree and sign conventions for total complexes
# Project directly from the model.
# Relations of composite complex shapes
# Project directly from the model.
# Homology and cycles of opposite complexes
# Project directly from the model.
# Returning from opposite complexes
# Project directly from the model.
# Passing to opposite complexes
# Project directly from the model.
# Integral bases for coprime differents
# Project directly from the model.
# The action of the stabilizer on fraction fields
# Project directly from the model.
# Endomorphisms of fully invariant summands
# Project directly from the model.
# Fibres over isomorphic residue fields
# Project directly from the model.
# Common denominators for Ore fractions
# Project directly from the model.
# Identity maps on the Grassmannian and the Picard group
# Project directly from the model.
# Normalized factors and primary components
# Project directly from the model.
# Integral closure and square-zero extensions
# Project directly from the model.
# Divided powers of degree zero
# Project directly from the model.
# Finite linear and quadratic forms
# Project directly from the model.
# Exact quotients and orders of vanishing
# Project directly from the model.
# Graded direct sums and product spectra
# Project directly from the model.
# Roots of unity and cyclic characters
# Project directly from the model.
# Quotients and associativity of tensor products
# Project directly from the model.
# Algebra maps determined by pure tensors
# Project directly from the model.
# Scalar multiplication and finite support
# Project directly from the model.
# Polynomial evaluation and extension of scalars
# Project directly from the model.
# Transport of subalgebras and submodules
# Project directly from the model.
# Valuations under extension of scalars
# Project directly from the model.
# Polynomial representatives of power series classes
# Project directly from the model.
# Endomorphisms of algebraic field extensions
# Project directly from the model.
# Maps from a simple algebra
# Project directly from the model.
# Structure maps of a Hopf quotient
# Project directly from the model.
# Lifting to a perfection
# Project directly from the model.
# Extension of ideals over domains
# Project directly from the model.
# Frobenius and inertia under ring actions
# Project directly from the model.
# Extension of cofinal systems
# Project directly from the model.
# Recovery of compatible quotient maps
# Project directly from the model.
# Homogeneous parts of submodules and ideals
# Project directly from the model.
# Linear combinations with ideal coefficients
# Project directly from the model.
# Coefficient tests for ideal membership
# Project directly from the model.
# A section over an unramified algebra
# Project directly from the model.
# Lifting maps from formally smooth algebras
# Project directly from the model.
# Extending a basis by linear disjointness
# Project directly from the model.
# Multiplication of linearly disjoint subalgebras
# Project directly from the model.
# Endomorphisms on isotypic components
# Project directly from the model.
# Projection onto homogeneous components
# Project directly from the model.
# Recovering modules from matrix corners
# Project directly from the model.
# Coordinates on freely generated algebras
# Project directly from the model.
# Coefficients and weighted degree
# Project directly from the model.
# Bases for spaces of bounded degree
# Project directly from the model.
# Catalan and Schroder coefficients
# Project directly from the model.
# Multiplication and quotients by ideals
# Project directly from the model.
# Elementary symmetric coordinates
# Project directly from the model.
# Scalar extension and localization
# Project directly from the model.
# Images of kernel elements in localizations
# Project directly from the model.
# Transport of localized modules
# Project directly from the model.
# Injectivity after localization
# Project directly from the model.
# Maps between fraction rings
# Project directly from the model.
# The image of a localization in the fraction field
# Project directly from the model.
# Primes over a localized base
# Project directly from the model.
# Divisors and normalized factors
# Project directly from the model.
# Multiplicativity of the relative ideal norm
# Project directly from the model.
# Unit classes in Selmer groups
# Project directly from the model.
# The different and trace duality
# Project directly from the model.
# Trace duals and embedding matrices
# Project directly from the model.
# Restricting maps to integral closures
# Project directly from the model.
# Uniqueness of integral closures
# Project directly from the model.
# Traces and norms of integral elements
# Project directly from the model.
# Transporting integral elements
# Project directly from the model.
# Tensor and quotient presentations of derivations
# Project directly from the model.
# Differentials in a tower of algebras
# Project directly from the model.
# Presenting the module of differentials
# Project directly from the model.
# Equalizers of algebra maps under flat extension
# Project directly from the model.
# Submodules under flat base change
# Project directly from the model.
# Tensoring a linear equalizer
# Project directly from the model.
# Tensoring a linear kernel
# Project directly from the model.
# Coefficients after scalar extension
# Project directly from the model.
# Basis vectors and extended scalars
# Project directly from the model.
# Scalar extension of quotients
# Project directly from the model.
# Scalar extension on spaces of maps
# Project directly from the model.
# Restrictions of the induced pushout map
# Project directly from the model.
# Tensor comparisons for pushout squares
# Project directly from the model.
# Comparing compatible tensor bases
# Project directly from the model.
# A change of the tensor base
# Project directly from the model.
# Restriction of algebra lifts
# Project directly from the model.
# Products of algebra maps
# Project directly from the model.
# Interchanging tensor factors
# Project directly from the model.
# Tensor products and finite products
# Project directly from the model.
# Extension of scalars for linear maps
# Project directly from the model.
# Endomorphisms on tensor factors
# Project directly from the model.
# Realizing flat modules inside a faithful algebra
# Project directly from the model.
# Products of invertible submodules
# Project directly from the model.
# Evaluation and duality
# Project directly from the model.
# One sided inverses on invertible modules
# Project directly from the model.
# Cancelling inverse tensor factors
# Project directly from the model.
# Descending a derivation to a quotient
# Project directly from the model.
# Lifts across square zero ideals
# Project directly from the model.
# Compatibility along a structure map
# Project directly from the model.
# Forgetting and transporting derivations
# Project directly from the model.
# Differentiating coefficients and variables
# Project directly from the model.
# Adjoints and Kronecker products
# Project directly from the model.
# Reconstruction from coefficient tensors
# Project directly from the model.
# Selection of Witt coordinates
# Project directly from the model.
# Truncation and lexicographic order
# Project directly from the model.
# Coordinate polynomials for Witt vectors
# Project directly from the model.
# Residues of Teichmuller lifts
# Project directly from the model.
# Reduced fractions and orders of vanishing
# Project directly from the model.
# Maximal ideals and inverted denominators
# Project directly from the model.
# Components of prime spectra
# Project directly from the model.
# Rectangular and square Kronecker products
# Project directly from the model.
# Variable sets and tensor products
# Project directly from the model.
# Extending polynomial coefficients
# Project directly from the model.
# Insertion and deletion in symmetric powers
# Project directly from the model.
# Quadratic integers and Pell solutions
# Project directly from the model.
# Conjugating linear maps on group algebras
# Project directly from the model.
# Augmenting the standard resolution
# Project directly from the model.
# Transport and coinvariants
# Project directly from the model.
# Tensor ranks and coordinate slices
# Project directly from the model.
# Recursion on tuples of natural numbers
# Project directly from the model.
# Finite sums and products on tails
# Project directly from the model.
# Deterministic transitions and simulations
# Project directly from the model.
# Reduced rational powers
# Project directly from the model.
# Forgetting membership witnesses
# Project directly from the model.
# Contracting the standard resolution
# Project directly from the model.
# The norm and the Tate complex
# Project directly from the model.
# Connecting maps in group homology and cohomology
# Project directly from the model.
# Naturality under change of groups
# Project directly from the model.
# Inflation and restriction
# Project directly from the model.
# Continuous representations and cochains
# Project directly from the model.
# Splittings of the initial face
# Project directly from the model.
# Intertwining maps on pure tensors
# Project directly from the model.
# Associativity and units for tensor products of representations
# Project directly from the model.
# The augmentation of the periodic resolution
# Project directly from the model.
# From the cyclic resolution to the periodic complex
# Project directly from the model.
# Degree zero for cyclic groups
# Project directly from the model.
# Representing periodic homology classes
# Project directly from the model.
# Periodic homology and cohomology of finite cyclic groups
# Project directly from the model.
# Naturality of group homology and cohomology
# Project directly from the model.
# Identity morphisms of group complexes
# Project directly from the model.
# Comparing group homology and derived functors
# Project directly from the model.
# Surjectivity of low-degree homology projections
# Project directly from the model.
# Comparing the bar and standard resolutions
# Project directly from the model.
# Representatives of group boundaries
# Project directly from the model.
# First homology cycles and cohomology with trivial action
# Project directly from the model.
# Cycles and boundaries in group homology
# Project directly from the model.
# Naturality of coinvariant projections and induction
# Project directly from the model.
# Induction and tensor coinvariants
# Project directly from the model.
# Pointwise actions on finitely supported families
# Project directly from the model.
# From representations to modules over the group algebra
# Project directly from the model.
# Free representations and linearization
# Project directly from the model.
# Representations as actions on modules
# Project directly from the model.
# Induction at finite index
# Project directly from the model.
# Maps to and from trivial representations
# Project directly from the model.
# Induction and coinduction along a group homomorphism
# Project directly from the model.
# Maps defined on connected components
# Project directly from the model.
# The universal property of a locally directed gluing
# Project directly from the model.
# Reversing and mapping oriented edges
# Project directly from the model.
# Complementation, order duality and finite graph labels
# Project directly from the model.
# Two-step walks and induced graphs
# Project directly from the model.
# Enumerating walks of bounded length
# Project directly from the model.
# Walks along the factors of a Cartesian product
# Project directly from the model.
# Edges in graph products and complete bipartite graphs
# Project directly from the model.
# Shortening walks and detecting chords
# Project directly from the model.
# Vertex correspondences for induced subgraphs
# Project directly from the model.
# Mapping the path graph along a walk
# Project directly from the model.
# Graph maps induced by injections
# Project directly from the model.
# Inclusions into disjoint sums
# Project directly from the model.
# Graph copies and line graphs
# Project directly from the model.
# Comparing the maps induced by graph isomorphisms
# Project directly from the model.
# Isomorphisms of disjoint sums of graphs
# Project directly from the model.
# Transport along graph isomorphisms
# Project directly from the model.
# Unary, binary and paired encodings
# Project directly from the model.
# Lowering an encodable type
# Project directly from the model.
# Fibers and descent to a coequalizer
# Project directly from the model.
# Decoding values built from encodable types
# Project directly from the model.
# Embeddings and optional values
# Project directly from the model.
# Bijections preserving a specified point
# Project directly from the model.
# Transporting quotient relations
# Project directly from the model.
# Evaluating functions without arguments
# Project directly from the model.
# Separating the first argument of a heterogeneous function
# Project directly from the model.
# Sections and embeddings over an optional point
# Project directly from the model.
# Enumerating repeated occurrences
# Project directly from the model.
# Removing a distinguished point
# Project directly from the model.
# Pointwise operations on finite words
# Project directly from the model.
# Insertion and substitution in words
# Project directly from the model.
# Coordinates and endpoints of words
# Project directly from the model.
# Free condensed modules and abelian groups
# Project directly from the model.
# Discrete objects and locally constant maps
# Project directly from the model.
# Topological realization of condensed sets
# Project directly from the model.
# Open subdiagrams and gluing
# Project directly from the model.
# Regular functions in the function field
# Project directly from the model.
# Maps on projective spectra
# Project directly from the model.
# Standard opens in projective spectra
# Project directly from the model.
# Stalks under restriction and gluing of schemes
# Project directly from the model.
# Points, stalks and dense open subschemes
# Project directly from the model.
# Finite-stage descriptions of locally constant maps
# Project directly from the model.
# Recovering a presheaf from its value at a point
# Project directly from the model.
# Locally constant functions via finite quotients
# Project directly from the model.
# Diagonal tests over an affine target
# Project directly from the model.
# Sections of open subschemes and maps of closed subschemes
# Project directly from the model.
# Locally constant sections of discrete modules
# Project directly from the model.
# Realizing condensed sets as spaces
# Project directly from the model.
# Maps between relative spectra and affine group schemes
# Project directly from the model.
# Inverting a denominator on a principal open
# Project directly from the model.
# Evaluating a local section at a point
# Project directly from the model.
# Height bounds for homogeneous polynomial evaluation
# Project directly from the model.
# Mixed and unmixed extensions of a complex embedding
# Project directly from the model.
# A positive norm bound from an integral basis
# Project directly from the model.
# Integral rows and conjugated subgroups
# Project directly from the model.
# The action on roots of unity
# Project directly from the model.
# Characters of a monoid with cyclic unit group
# Project directly from the model.
# Distinct factors of a reduced minimal polynomial
# Project directly from the model.
# Domains of Diophantine partial functions
# Project directly from the model.
# Class number one for function fields
# Project directly from the model.
# Fourier expansion of homogeneous modular forms
# Project directly from the model.
# Families of modular and cusp forms
# Project directly from the model.
# Periodic Dirichlet series in the half plane of convergence
# Project directly from the model.
# Naturality of restriction to an affine open
# Project directly from the model.
# Integral closure of the integers in the rationals
# Project directly from the model.
# The base field of a CM extension
# Project directly from the model.
# Sections of a composite module map
# Project directly from the model.
# Pullback and pushforward of sheaves of modules
# Project directly from the model.
# Sections and stalks of a module on a spectrum
# Project directly from the model.
# Global sections and the affine module adjunction
# Project directly from the model.
# Restrictions of partially defined scheme morphisms
# Project directly from the model.
# Coordinate pullbacks on affine space
# Project directly from the model.
# Comparing decomposition and inertia fields
# Project directly from the model.
# Values of convergent curve L-series
# Project directly from the model.
# Omega limits of families of maps
# Project directly from the model.
# Fibers specified by a unique index pair
# Project directly from the model.
# Permutations on complementary subsets
# Project directly from the model.
# Counting and evaluating finite coordinate families
# Project directly from the model.
# Refinement of equivalence classes
# Project directly from the model.
# Embedding and encoding dependent pairs
# Project directly from the model.
# Transport along equivalences by functors
# Project directly from the model.
# Composition of binary tree relabelings
# Project directly from the model.
# Reconstruction from a table of prime exponents
# Project directly from the model.
# Adjacency in edge presentations and directed graphs
# Project directly from the model.
# Cardinalities and finite multiplicities
# Project directly from the model.
# Comparing cyclotomic extensions of the same field
# Project directly from the model.
# Choosing the image of a primitive root
# Project directly from the model.
# Double duality and annihilators of multiplicative characters
# Project directly from the model.
# Rational absolute values and real places
# Project directly from the model.
# Reconstructing a p-adic integer from its residues
# Project directly from the model.
# Products over admissible absolute values
# Project directly from the model.
# Finite updates and operations on distinct fibers
# Project directly from the model.
# Eliminating constant and dependent pairs
# Project directly from the model.
# Embeddings and families over fibers
# Project directly from the model.
# Diagonal and restricted unordered pairs
# Project directly from the model.
# Ranks and complete enumerations
# Project directly from the model.
# Pairs of occurrences and cyclic lists
# Project directly from the model.
# Descent to quotients and decomposition into fibers
# Project directly from the model.
# Order comparisons on finitely supported vectors
# Project directly from the model.
# Uniformity of quotient polynomial functors
# Project directly from the model.
# Index and rank in the graph of a tuple
# Project directly from the model.
# Principal blocks and entrywise maps
# Project directly from the model.
# Splitting and assembling a block matrix
# Project directly from the model.
# Weighted sums and symmetric products
# Project directly from the model.
# Heights of vectors and field elements
# Project directly from the model.
# Restriction and extension of finitely supported sections
# Project directly from the model.
# Restriction and evaluation of finitely supported functions
# Project directly from the model.
# Splitting a finitely supported function into fibers
# Project directly from the model.
# Induced subgraph inclusions and trail edges
# Project directly from the model.
# Components after deleting finite vertex sets
# Project directly from the model.
# Triangles in a tripartite graph
# Project directly from the model.
# Images and reversal of paths
# Project directly from the model.
# Reconstruction from chains in a graph
# Project directly from the model.
# First and last darts of a walk
# Project directly from the model.
# Composition and underlying maps of structures
# Project directly from the model.
# Translating terms and formulas
# Project directly from the model.
# Maps out of sums of first order languages
# Project directly from the model.
# Fiberwise and lexicographic comparisons
# Project directly from the model.
# Currying and transport over dependent sums
# Project directly from the model.
# Changes of presentation for dependent pairs
# Project directly from the model.
# Local factors of a Weierstrass curve
# Project directly from the model.
# Affine representatives of points on Weierstrass curves
# Project directly from the model.
# Conjugation on a CM field and its units
# Project directly from the model.
# Ordered factor pairs of positive integers
# Project directly from the model.
# Successive reductions of a p-adic integer
# Project directly from the model.
# Multiplicity of infinite places
# Project directly from the model.
# Fundamental systems of units
# Project directly from the model.
# Canonical embedding and the integer lattice
# Project directly from the model.
# Cusp width and strict periods
# Project directly from the model.
# Multiplicative characters on units
# Project directly from the model.
# Least members of nonempty sets of positive integers
# Project directly from the model.
# Increasing enumeration of infinite subsets
# Project directly from the model.
# Reciprocals away from zero
# Project directly from the model.
# Extending by zero on a disjoint union
# Project directly from the model.
# Switching finite support functions on a subset
# Project directly from the model.
# Pasting along a subset and its complement
# Project directly from the model.
# Integer boxes with finitely supported endpoints
# Project directly from the model.
# Locating points in a partition
# Project directly from the model.
# Boxes of finitely supported sequences
# Project directly from the model.
# Sparse tables with general additive coefficients
# Project directly from the model.
# Finite families of finitely supported rows
# Project directly from the model.
# Reindexing functions of finite support
# Project directly from the model.
# Sections of a family of sublattices
# Project directly from the model.
# Exceptional sets below a regular cardinal
# Project directly from the model.
# Extending a binary operation by bottom
# Project directly from the model.
# Successors and predecessors at adjoined endpoints
# Project directly from the model.
# Removing an adjoined endpoint
# Project directly from the model.
# Order isomorphisms as surjective embeddings
# Project directly from the model.
# Product embeddings from relation isomorphisms
# Project directly from the model.
# Slices of a lexicographic relation
# Project directly from the model.
# Transporting relation embeddings and isomorphisms
# Project directly from the model.
# Reversing and complementing binary relations
# Project directly from the model.
# Products and coproducts of filters
# Project directly from the model.
# Convergence of relations and partial functions
# Project directly from the model.
# Quantification and implication of formulas
# Project directly from the model.
# Definability under composition
# Project directly from the model.
# Homogeneity of the addition and subtraction map
# Project directly from the model.
# Partial derivatives in projective and Jacobian coordinates
# Project directly from the model.
# Negation and equivalence in an interpretation
# Project directly from the model.
# First order axioms of binary relations
# Project directly from the model.
# Dependent and disjoint families of matroids
# Project directly from the model.
# Ground sets of direct sums
# Project directly from the model.
# Rows and columns of Young diagrams
# Project directly from the model.
# Monochromatic lines and alphabet maps
# Project directly from the model.
# Horizontal, vertical and product lines
# Project directly from the model.
# Adjacency in covering graphs and multipartite graphs
# Project directly from the model.
# Parts of a vertex partition
# Project directly from the model.
# Vertex maps of subgraphs
# Project directly from the model.
# Restriction and intersection of subgraphs
# Project directly from the model.
# Entries of the unoriented incidence matrix
# Project directly from the model.
# Tripartite graphs generated by triangles
# Project directly from the model.
# Identity maps of quivers
# Project directly from the model.
# Sections of dependent sums and inverse equivalences
# Project directly from the model.
# Injective and bijective presentations
# Project directly from the model.
# Dependent finitely supported functions
# Project directly from the model.
# Pairing and iterating partial functions
# Project directly from the model.
# Tuples graded by their total
# Project directly from the model.
# Decomposing natural numbers into ordered sums
# Project directly from the model.
# Partial recursive functions of two variables
# Project directly from the model.
# Changing states and input alphabets
# Project directly from the model.
# One-step paths with silent moves
# Project directly from the model.
# Determinization and Boolean operations on languages
# Project directly from the model.
# Prefix operations on trees
# Project directly from the model.
# Block diagonals with varying sizes
# Project directly from the model.
# Joining and partitioning rectangular arrays
# Project directly from the model.
# Relations on quotient structures
# Project directly from the model.
# Expansion of the order language
# Project directly from the model.
# Images and preimages of substructures
# Project directly from the model.
# Generating a substructure
# Project directly from the model.
# Amalgamation and joint embeddings
# Project directly from the model.
# Conjugation of number field embeddings
# Project directly from the model.
# Determinants and periods of matrix groups
# Project directly from the model.
# Congruence groups at positive level
# Project directly from the model.
# Grouping a sparse array by its first coordinate
# Project directly from the model.
# Independent linear changes of coordinates
# Project directly from the model.
# Restriction of sparse families
# Project directly from the model.
# Nonzero coordinates and their support
# Project directly from the model.
# Binary maps on filters
# Project directly from the model.
# Filters of images and iterated limits
# Project directly from the model.
# Currying a dependent function
# Project directly from the model.
# Permutations preserving each fibre
# Project directly from the model.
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
        L.append("No mathematical rows remain blocked.")
    if extra_blocks or extra_open:
        L.append("")
        L.append("## Technical declarations outside the mathematical queue")
        L.append("")
        L.append("| Reason | Otherwise blocked | Otherwise open |")
        L.append("| --- | ---: | ---: |")
        for reason in reasons:
            L.append(f"| {reason} | {counts[(reason, 'blocked')]} | {counts[(reason, 'open')]} |")
        L.append("")
        opened = sum(counts[(shape, "open")] for shape in shapes)
        stuck = sum(counts[(shape, "stuck")] for shape in shapes)
        L.append("| Work queue | Blocked | Stuck | Open |")
        L.append("| --- | ---: | ---: | ---: |")
        L.append(f"| Mathematical | {blocked} | {stuck} | {opened} |")
        L.append(f"| Including technical declarations | {blocked + extra_blocks} | {stuck} | {opened + extra_open} |")
        L.append("")
        L.append("Both queues omit the instance declarations described above. The file")
        L.append("`.mathlib-gap/technical.tsv` lists each technical declaration and its original status.")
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
    open_rows = [x for x in ledger if x["status"] == "open"]
    if open_rows:
        ready = sum(1 for x in open_rows if not x["classes_missing"])
        L.append(f"Of the open rows, {ready} ask for no class that the vocabulary does not give.")
        L.append("")
        L.append("## The first open rows")
        L.append("")
        L.append("| Rank | Name | Shape | Phrase | Uses | Classes it needs first |")
        L.append("| ---: | --- | --- | --- | ---: | --- |")
        for x in open_rows[:50]:
            L.append(f"| {x['rank']} | `{x['name']}` | {x['shape']} | {x['phrase']} | {x['uses']} | "
                     + " ".join(f"`{c}`" for c in x["classes_missing"].split()) + " |")
        L.append("")
    else:
        L.append("There are no open mathematical rows.")
        L.append("")
    with open(SUMMARY, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(L))


if __name__ == "__main__":
    main()
