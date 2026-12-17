# What the rows of the ledger need outside the vocabulary

Notes of the workers that added rows in segments (README.md, Working in parallel), 2026-12-06:
what a row needed in the lists above the segments or in the core, and was therefore not done.
`K0 + i` and `C0 + j` are the numbers of the segment named in the heading
(`Leanify/Library/Types.lean`). An entry leaves this file when it is done.

Seen when the segments were put together: `finitely presented` is an adjective of modules
(segment B) and of algebras (segment D); an algebra is a module too, and of two modifiers
that fit a noun the first in the list is read, so the one of modules is listed after the one of
algebras (in the modifiers of segment D). The same care is needed for every adjective that two
structures have of which one gives the other.

Class 203 (`CommMonoidWithZero`, batch 27) has the Lean name of class 152: one of the two
should go.

## Segment A

- Core (statement writer): the classes of a type are written in the order of the phrase, so an adjective before the noun whose class needs a structure named after the noun fails: `an atomistic partially ordered set bounded below` gave "IsAtomistic needs OrderBot X, which the types of the claim do not have" (adjective class before OrderBot). Ordering the classes of a type by their `needs` would fix it. Worked around in the segment: `complemented`, `atomic`, `coatomic`, `atomistic`, `coatomistic` have two entries each, a prenominal one that asks for the bound and then the class, and a non-prenominal one with the class alone (used when said of a type). If the core orders classes, the pairs can become one `kindAdj` each.
- `gives` above the segments: class 34 (LinearOrder) should give 81 (Lattice): in a totally ordered set `the closed interval between $a$ and $b$` (Set.uIcc, needs Lattice) and the lattice words are not found. Class 81 (Lattice) should give 149 and 150 (SemilatticeSup/Inf); then `sup-irreducible`, `sup-prime`, `sup-closed` (and the inf- ones) could ask for the semilattice only (their wrappers are typed `[Lattice α]` now). Class 84 (BooleanAlgebra) should give 195 (BoundedOrder) and K0+16 (ComplementedLattice); class 83 (CompleteLattice) should give 195 (BoundedOrder), K0+8, K0+9 and K0+14; class 220 (Frame) and 129/221 (Heyting, co-Heyting) should give K0+0 / K0+1; class 141 (WellFoundedLT) with a linear order gives K0+29 only by Lean's instance, not by `gives` (fine as it is).
- Readings that did not work: `... such that $b\le a$ does not hold` (written `$b\not\le a$` instead); a lower adjoint in a Let (`let $l\colon X\to Y$ be a lower adjoint of $u$`) is not read, the predicate form (`If $l$ is a lower adjoint of $u$`) is.
- `scripts/mathlib_item.py gate` stage 5 fails with FileNotFoundError when another new test folder has no `check.txt` yet (two new articles in one round: run the gate of the second before trusting stage 5).

## Segment B

- **`gives` on classes above the segments** (none was edited): 3 (Monoid) should give 79 (Semigroup); 5 (CommGroup) should give 80 (CommMonoid) — without it a lattice-ordered group `[5, 81, 174]` is refused and `mabs` has no type to be said of; 93 (StarRing) should give `K0 + 51` (StarMul), so that `with trivial star` and the star nouns apply to star rings; 11 (CommRing) should give `K0 + 41` and `K0 + 42`, 143 (CommSemiring) `K0 + 38` and `K0 + 39`; 24 (AddCommGroup) should give `K0 + 9` (AddCancelCommMonoid); 4 (Group) should give `K0 + 4`, `K0 + 5`; 203 (CommMonoidWithZero) and 12 (Field) do not give `K0 + 11` (IsCancelMulZero), which is an instance in Mathlib for domains.
- **Forms the reader lacks**: `the spectrum of $a$ over $K$ is a subset of the quasispectrum of $a$ over $K$` ("not read as a noun: subset") — `is a subset of` between two notions that are sets of a bound type; the claims are stated element by element instead. `Let $G$ be a group and a lattice` (two nouns of types for one type). `$a$ is additively commuting with $b$` (a modifier with `with` after `is`). `Then $M$ is finitely generated` of a module (the adjective is of groups only). `Then $1$ is …` with a numeral of the type as the subject. `x \triangleleft y` as a notation (the words `the shelf action of $x$ on $y$` are read).
- **Test claims that only bind the type** (the class is checked by ModelsCheck, the phrase by the reading): unique products and sums, torsion-free and cyclic additive groups, sets with a star, the modules and algebras over a ring, the normalizer condition, `quasiregular`, exponential characteristic `p`.
- `tests/GapRings` and `tests/GapActions` use nothing of other segments; segment B uses the numbers 185, 187–192, 203, 212, 215, 217, 218 of batches 27–29 (above the segments).

## Segment C

- `gives` on classes above (now each implication is a claim proved by an instance, but a notion that needs the weaker class is not found on the stronger one): 18 ConnectedSpace → K0+16 (PreconnectedSpace); 62 LocallyCompactSpace → K0+17 (WeaklyLocallyCompactSpace); 19 DiscreteTopology → K0+18 (AlexandrovDiscrete); 17 T2Space → K0+14 (QuasiSeparatedSpace); 86 IsTopologicalGroup → K0+1 (ContinuousInv); 88 IsTopologicalAddGroup → K0+0, K0+2 (ContinuousNeg, ContinuousSub); 159 ContinuousMul → K0+4; 172 ContinuousAdd → K0+5; 87 IsTopologicalRing → K0+6; 173 (topological semiring) → K0+7; 163 OrderClosedTopology → K0+8, K0+9; 158 BorelSpace → K0+20; 157 StandardBorelSpace → K0+22; 15 MetricSpace → K0+31 is false in general (only complete ones), so none there.
- Class 39 (NormedField) gives [12, 15] and not the norm: `$\|xy\|$` is not read in a normed field or a densely normed field ("an element of $K$ where a number is expected"); it should give 208 (NormedDivisionRing) or 91 (NormedRing). The claims of K0+51, K0+52 are therefore about a normed division ring.
- Core: in `Every KIND is ADJ` an adjective of subsets (type SP) wins over the adjective of types with the same word (`Every compact metric space is complete` became `Complete(X as a set)` and changed tests/TypeDefs claim 17); with `Let $X$ be …. Then $X$ is ADJ` the adjective of types wins. I made `discrete`, `separable`, `complete`, `preirreducible` of subsets nouns (`a discrete subset`) instead; the core could prefer the adjective of types in both forms.
- Core: after `has`, a phrase with the word `identity` or `one` is not read (`$K$ has identity of norm one`): NormOneClass is `with unital norm`.
- Constant 185 (`complete subset`, of a metric space) and C0+5 (`complete set`, of a uniform space) are the same Mathlib `IsComplete`; 185 could ask for class 144 instead of 15 and take both phrases.
- Two kinds for classes the vocabulary had already: `topological additive group` ([13, 24, 88]) and `linearly ordered topological space` ([13, 34]); they could move to the lists above.
- `leanify.sty`/docs untouched; the ledger untouched (rows above are to be marked).

## Segment D

- CORE LIST, `finite` (class 21, `Finite`): before a noun over another type it says that the type is a finite set, so `a finite separable extension of $K$`, `a finite algebra over $R$` are read wrongly without a warning. My segment has the nouns `finite extension`, `finite field extension`, `finite galois extension` (with `Module.Finite`, class 36); the adjective itself would have to mean `Module.Finite K L` where the noun is over another type.
- GIVES on classes above the segments (none is needed for my tests; they would let a sentence use both): 104 (`IsDedekindDomain`) should give K0+32 (`IsDedekindRing`); 42 (`Group.FG`) should give K0+46 (`Monoid.FG`); 57 (`PerfectField`) nothing. Inside my segment I did not write `gives` between my own classes (IsGalois gives Normal and Algebra.IsSeparable, Etale gives FormallyEtale, …): Lean finds these instances in the proofs, the reader does not need them.
- NEW PREPOSITION OF NOUNS OF TYPES: my nouns `extension`, `fraction field`, `algebraic closure`, `separable closure` take the other type after `of` (and `over`); before, `over` was the only preposition of nouns of types. 420 of 420 readings unchanged in my copy; check again with the other segments.
- ADJECTIVES WITH SEVERAL MEANINGS that my segment adds a meaning to (chosen by the structures of the noun): simple, semisimple, nilpotent, perfect, regular, normal, separable, finitely generated, finitely presented, invertible, reflexive, smooth, integral, residually finite. If another segment adds the same word for the same noun there are two readings.
- NOTION `rank of $v$` (set of vectors) uses the existing constant 63 (`dimOf`), no new constant. `exponent of $v$` (`Monoid.exponent`) was added with its additive form although it is no row of my slice.
- CORE FORMS that were missing (I rewrote the test sentences): `Then $R$ has the rank condition` (`has` + a modifier `with the …`: `has invariant basis number`, without an article, is read); `Then $R$ is a ring with the rank condition` (a noun with a modifier after it as a predicate of a type); `$f'$` of a polynomial; the numeral `$0$` as a polynomial (`the Wronskian of $f$ and $f$ equals $0$`: type mismatch); `$f$ times the derivative of $g$` (words for a product of two notions).
- PINS: K0 and C0 of segment D move when segments A–C have entries: `leanify prepare` for tests/GapExtensions, tests/GapModules, tests/GapGroups after the segments are put together (check.txt should stay the same, it has no numbers).
- A proof detail: `Algebra.FiniteType.of_finitePresentation` is an instance for commutative `A` only, so the claim is about a commutative algebra.

# Round 2 (2026-12-06)

Seen when the segments of round 2 were put together:

- `of Krull dimension at most $v$` was a modifier of ordered sets (segment A) and of commutative
  rings (segment D): of two modifiers with the same words the first in the list is read, whatever
  the noun, so the one of rings was not read. The one of ordered sets is now `with chains of
  length at most $v$`. A core change that tries the next modifier when the classes do not fit
  would let both keep the words.
- Properties that Mathlib states as definitions and not as classes (`IsMulTorsion`,
  `Monoid.ExponentExists`, `Group.IsVirtuallyNilpotent`, `IsFiniteLength`, `IsIsotypic`,
  `IsLasker`) cannot be classes of the vocabulary: ModelsCheck needs a class. They are classes of
  their own in `Leanify.Types` (`IsMulTorsionType`, …) with the definition as their field.
- `HasRankNullity` has a universe parameter for its modules: `HasRankNullityType` fixes it at
  the universe of the article's types. Its phrase `with the rank-nullity theorem` has no test yet.
- `Subgroup.IsComplement S T` of two subsets is not symmetric (the inverses are); a claim of
  symmetry was false and is not in the tests.
- Two wrappers had the same name in two segments (`KrullDimLEOf`): a wrapper's name should name
  its segment's object (`RingKrullDimLEOf`).
- The workers of segments C, D and E stopped before their reports (a limit of the model): their
  rows were taken from the entries that their test articles use.

## Segment A (round 2)

- **`gives` above the segments** (not edited): class 129 (HeytingAlgebra) should give `SegA1.K0 + 0` (GeneralizedHeytingAlgebra, already in backlog.md); the Heyting notions of this round are typed for HeytingAlgebra and could then ask for the generalized one. Class 81 (Lattice) should give 150 (SemilatticeInf): `Set.Intersecting` is wrapped with `[Lattice α] [OrderBot α]` instead of Mathlib's `[SemilatticeInf α] [OrderBot α]`.
- **Forms the reader lacks** (sentences were written around them):
  - a modifier of a map of a set to itself: `$f$ is commuting with $g$` and `a map $f\colon X\to X$ commuting with $g$` are not read (Function.Commute is not added).
  - `Then $X$ is of Krull dimension at most $1$`: a phrase with a number as a predicate of a type ("is said of two types that sentences bind").
  - `Then the least element of $L$ is a compact element`, and `X is a subset of Y` between two notions: a notion as the subject of a noun.
  - a phrase that begins with `closed` (`closed under directed suprema`) is not read after `is`: the adjective `closed` takes it. The phrases are `stable under …` and `directed-sup-closed`.
  - `let $f\colon X\to Y$ be a normal function`: the adjective `normal` before `function` with a signature; the predicate form is read.
  - `Let $A\subseteq M$ be free of three-term geometric progressions` (a phrase after the noun in a `Let … \subseteq`); the predicate form and the adjective `progression-free` are read.
  - `If $R$ is directed, then for every $a\in X$ there is …` is not read; with the elements bound before (`Let $a,b\in X$. If $R$ is directed, then there is …`) it is.
- **Phrases with a neighbour.** `dissociated` has two entries (additive abelian group, abelian group), structures that do not give each other. `of Krull dimension at most $n$` (preordered sets, this segment) stands next to `of Krull dimension at most one` (rings, segment D1). `directed` is now also an adjective of a relation, next to the one of subsets and the noun `directed set`.
- **Unique** gives Nonempty (20) and Finite (21); **Encodable** gives Countable (113).
- Claims that only bind the type or the element (class or predicate checked by ModelsCheck, phrase by the reading): Jordan-Hölder lattice, finite- and infinite-dimensional order, Krull dimension, compact element, power-multiplicative function.

## Segment B (round 2)

- **An article's own definition against a modifier of the vocabulary.** `tests/TypeMaps` defines `conjugate to`; a modifier with the same words in the vocabulary makes the sentence "have several meanings (in types and this article)". The article's definition should win (core). Until then `IsConj` is read as the noun only.
- **`gives` on classes above the segments** (none edited):
  - 3 (Monoid) → 79 (Semigroup) and 205 (MulOneClass); the first blocks `DecompositionMonoid`.
  - 152 (CommMonoidWithZero) → 185 (MonoidWithZero); then `K0 + 4` (NormalizedGCDMonoid) and `K0 + 5` (StrongNormalizationMonoid) could give `K0 + 3` (NormalizationMonoid), and `the normalization of $a$` would be read in them.
  - 4 (Group) → `K0 + 1` (InvolutiveInv); 168 (AddGroup) → `K0 + 0` (InvolutiveNeg); 10 (Ring) → `K0 + 2` (HasDistribNeg); 12 (Field) and 55 (DivisionRing) → nothing new.
  - `SegB1.K0 + 9` (AddCancelCommMonoid) → `K0 + 11` (AddCancelMonoid); 59 (EuclideanDomain) could give 153 (GCDMonoid) only with a choice of instance, so the two greatest common divisors stay apart.
- **Class 203 against class 152** (both `CommMonoidWithZero`): `a proper divisor of` needs class 152 and is not found in `a commutative monoid with zero` (the kind has 203); the claim is stated in a GCD monoid. One of the two classes should go.
- **`Field.FG`**: `finitely generated` has `Monoid.FG` in a closed segment; a field is a monoid, so the entry for fields must be listed before it.
- **Forms the reader lacks:**
  - `Then $M$ is a nilpotent Lie ring module over $L$` (a noun over another type as a predicate of a type): "nilpotent needs the structure ring".
  - `a commutative ring of mixed characteristic zero and $p$ and let …`: a phrase with `and` before its number is cut at the `and`; the phrase is `of mixed characteristic $p$`.
  - A numeral as the subject (`Then $1$ is at most the Kleene star of $a$`), as in round 1.
- **Claims that only bind the type** (the class is checked by ModelsCheck, the phrase by the reading): strong normalization monoids, multiplicatively archimedean, formally real, mixed characteristic, the Lie ring modules, the additive action sets.

# Round 3 (2026-12-06)

Seven workers (segments A–F and the fields of numbers) took the 1603 open rows: 352 done,
798 stuck, 346 skip, 107 left open (`not tried`); `ValuativeRel`, a skip row, is done with
them. What several of them met:

- **A constant cannot need a property class** (a class with `prop := true`). The reader looks
  for a constant's classes among the data classes of the type only (`Elab.classesOf`, not the
  properties), so a notion or modifier whose constant needs `Nonempty`, `WellFoundedLT`,
  `IsDomain`, `Finite`, `IsOrderedAddMonoid`, `Archimedean`, `IsTopologicalRing` or
  `IsStrictOrderedRing` is never applied, even where the binder states the property. Seen in
  segments A (`Function.argmin`, `argmax`, `invFunOn` stuck), B (`toIcoMod` and the other
  reductions: classical `if` in the wrappers), D (`IsPurelyInseparable.exponent`,
  `elemExponent`, `IsStandardSmooth.relativeDimension`: `if h : … then … else 0`; `SameRay`
  over ℝ only), E (`Polynomial.cyclotomic'` over a field; maximum cliques with `Fintype`)
  and F (`the exponential of $x$` asks for a normed ring). Letting the needs of a constant
  accept the properties that the binder states would open these rows and simplify the wrappers.
- **`gives` above the segments** (none edited):
  - 11 (CommRing) → 152 or 203 (CommMonoidWithZero), 80 (CommMonoid) and 185
    (MonoidWithZero). Without it `normalized GCD monoid` (`SegB2.K0 + 4`) and `normalization
    monoid` (`SegB2.K0 + 3`) cannot be said of a commutative ring or a unique factorization
    domain: `Polynomial.content`, `Polynomial.primPart`, `UniqueFactorizationMonoid.radical`,
    `UniqueFactorizationMonoid.moebius`, `EuclideanDomain.divRadical` stay stuck, and
    `HasEnoughRootsOfUnity` is read on commutative rings only.
  - 83 (CompleteLattice) → 195 (BoundedOrder): `atom`, `coatom`, `least element of $v$` in a
    complete lattice. 81 (Lattice) → 149, 150 (the semilattices), as in rounds 1 and 2.
  - 93 (StarRing) → `SegB1.K0 + 49` (Star): `SelfAdjointDecompose` needs `[10, 93, 33]` now.
  - 27 (NormedSpace ℝ) → 35 at ℝ (`Module ℝ`), as class 40 does over a type of the article:
    then `with separating dual`, `polynormable` (stated for real topological vector spaces) and
    `Montel`, `quasi-complete` (for real normed spaces) are read of both kinds of space.
  - 39 (NormedField) → the norm (25, or 208/91), as in round 1: `\|x\|` of an element of a
    normed field or an RCLike field is not read.
  - 196 (PseudoEMetricSpace) → `SegC3.K0 + 12` (EDist); `Set.infsep` asks for class 196 now.
  - `CStarAlgebra` (segment F) gives 91, 93, 29, 94 but not `NormedAlgebra ℂ`, `StarModule ℂ`
    (a class without arguments cannot give a class over `C`). The older noun `$C^*$-algebra`
    (six classes) is not Mathlib's `CStarAlgebra`; it could bind that class.
- **Class 203 against class 152** (both `CommMonoidWithZero`), again: `proper divisor of $v$`
  is not found in `a commutative monoid with zero`. One of the two should go.
- **Notations missing**: an additive action that is not a torsor (`g +ᵥ x`: `MeasurableVAdd`,
  `MeasurableConstVAdd`, `IsCancelVAdd`, `AddDistribAddAction` have no claim) and an action of
  a monoid or a semigroup (`MulActionWithZero`, `SemigroupAction`).
- **Forms the reader lacks** (the claims were written around them):
  - `has` with a `with …` phrase that has a variable or a number (`$A$ has entries in $S$`,
    `$K$ has enough roots of unity of order $1$`), that begins with `the` (`has the Tietze
    extension property`) or that is a noun (`$E$ has a separating dual`).
  - a phrase with a number after `is` (`Then $X$ is of small inductive dimension at most $0$`),
    and a `kindNum` phrase that does not end with its number (`pretransitive on tuples of $n$
    distinct points` is cut after `$n$`).
  - a `kindNum` over another type: `an action set over $G$ pretransitive on tuples of distinct
    points of length $n$` looks for the group's classes on the noun's own type
    (`MulAction.IsMultiplyPretransitive`, `IsMultiplyPreprimitive`,
    `Algebra.IsStandardSmoothOfRelativeDimension` stuck).
  - a notion of two types (`the Gromov-Hausdorff distance between $X$ and $Y$`), and a notion
    whose two arguments are graphs on two types (`killCopies`, `copyCount` are of graphs on the
    same type).
  - `the number of …` is always read as a count, so a notion named `number of … in $v$` is never
    reached (`copy count of $v$ in $v$`).
  - a notion that begins with a variable and a hyphen (`the $p$-adic valuation of $n$`) or a
    constant notion (`the golden ratio`) as a subject: read only in `We write … for …`.
  - a notion inside a notion before its last argument, `Then $A$ is a subset of NOTION`,
    `$x$ is an element of NOTION`, `let $g$ be the generic point of $X$`.
  - negated modifiers (`$t$ is not adjacent to $s$ in $G$`), `there is $u\in V$ with … such
    that …`, `$A_{ij}$` of a matrix bound by a noun, `Let $A,B\subseteq E$ be ADJ`, negative
    numerals as elements (`$ii=-1$`), `\|x\wedge y\|`, `For every complex number $z$ with $a$
    and $b$, …`, a noun with `of` in its words (`clique of maximum size`), a phrase that begins
    with an article after `is` (`an extremum of $v$ on $v$`).
  - a modifier of an element with a type bound over the element's type after it (`$c$ is
    regular on $M$`, `IsSMulRegular`, 140 uses).
  - nouns of maps with a complement (`a covering map on $A$`, `a local homeomorphism on $A$`)
    would be second readings of nouns the vocabulary has; `continuous on $A$` (`ContinuousOn`)
    is not in the vocabulary; `finite-dimensional real normed space` is not read (class 36 is
    over a type of the article).
- **Render**: a constant of three arguments whose name has `#1`/`#2` is rendered by the
  two-argument rule (`\operatorname{H}_{#1}(#2,#3)`); the hyperoperation is
  `\operatorname{hyperop}` for now.
- **Proof support**: the lemma `prime_of` (the vocabulary's primality to `Nat.Prime`) is written
  in `tests/GapArithmetic3/Proofs.lean` and `tests/GapNumbers3/Proofs.lean`; it could move to
  `Leanify/Integers.lean`. `Leanify.Arithmetic.toRat` could move to the core too.
- **Words chosen to avoid a clash**: `number of primes below $v$` (`Nat.primeCounting'`; `less
  than` changed a reading of tests/Arithmetic), `signum of $v$` (`sign of` is of permutations),
  `$v$th integer root of $v$`, `positive part of the logarithm of $v$`, `unit vector in the
  direction of $v$` (`normalization of` is of normalization monoids), `copy count of $H$ in $G$`.
  `strictly between $v$ and $v$` (betweenness, segment F) is a prefix of the circular one of
  segment A2, which tests/GapPosets still reads. `projective` is now said of compact Hausdorff
  spaces and of modules (told apart by the noun). `commutative $C^*$-algebra` is one noun now.
- **Claims that only bind the type** (class checked by ModelsCheck, phrase by the reading):
  13 rows of segment C (marked in their notes) and in segment D the valuative relations and
  extensions, enough roots of unity, integrally closed in, strongly transcendental, torsion
  modules, standard open immersions, differential algebras, Liouville extensions, epimorphic
  algebras, the constants of the base, divisible and rootable groups, fixed points and
  quasi-preprimitive actions of additive groups, the derived length, the exponents and the
  relative dimension.
- **Ledger**: `Chebyshev.theta`, `Chebyshev.psi`, `Nat.fermatNumber`, `mersenne`,
  `Real.sigmoid` are `skip`: older entries read them with meanings in the core language, not
  with Mathlib's names. `ValuativeRel` is `done` (class `valuative relation`, segment D).
- Wrappers with classical decidability (segment A: `UV.compress`, `Equiv.swap`,
  `Set.piecewise`) take the instances from `Classical`; the proofs use `classical` to match.

# After round 3: properties as needs (2026-12-06)

Done from the list above:

- **A constant may need a property class.** `Vocab.instancesFor` reads an entry at a type
  when the structures fit, whatever properties its constants need; `Elab.addClaim` asks that
  the claim state each such property of the type (a binder in force or a hypothesis: the
  classes that the closed claim states, `Tm.insts`, with what they give), and `Elab.addGlob`
  refuses a definition that uses one. Tests: `tests/GapProperties` (`Polynomial.cyclotomic'`
  over an integral domain, said by the binder and by a hypothesis;
  `UniqueFactorizationMonoid.radical`, `Function.argmin`; and `Polynomial.content`,
  `Polynomial.primPart`, which needed only that a commutative ring give class 152).
- **`gives`**: 11 (CommRing) → 152, 203; 12 (Field), 55 (DivisionRing), 59 (EuclideanDomain)
  → 48 (IsDomain); 81 (Lattice) → 149, 150; 83 (CompleteLattice) → 195; 93 (StarRing) → 324
  (Star); 196 (PseudoEMetricSpace) → 614 (EDist). 425 of 425 readings stayed the same.
- The segments of round 3 are closed (`SegA3` … `SegF3`); one open segment `SegA` follows
  (classes from 681, constants from 751). Open more before a parallel round.

Still open from the list, now within reach:

- rows stuck for a property: `Function.argmax`, `Function.invFunOn` (segment A);
  `UniqueFactorizationMonoid.moebius`, `EuclideanDomain.divRadical` (segment D); `SameRay`
  over an ordered field of the article; `the exponential of $x$` in a topological ring.
- wrappers that decide a property by a classical `if` and could ask for it instead:
  `toIcoMod`, `toIocMod`, `toIcoDiv`, `toIocDiv` (B3); `IsPurelyInseparable.exponent`,
  `elemExponent`, `Algebra.IsStandardSmooth.relativeDimension` (D3); maximum cliques with
  `Finite` instead of `Fintype` (E3). Changing them changes the claims of their tests.
- with the new `gives`: the lattice words of segments A1–A3 typed `[Lattice α]` could ask
  for a semilattice; `SelfAdjointDecompose` (B3) for `Star`; `Set.infsep` (C3) for `EDist`.
- of two entries with the same words, the first whose structures fit is read; an entry that
  needs a property now fits wherever its structures do, so it stands after an entry of the
  same words without the property.

# Families, sets of subsets and verbs (2026-12-06)

- **Families.** `Let $(A_i)_{i\in I}$ be a family of NOUN` binds `A` as a map of the elements of
  `I` (a set that the article binds) whose every value is an object of the noun
  (`Notation.familyVars` writes it `let $A$ be a family of … indexed by $I$`, which
  `nounPhrase` reads; `indexed by` is a family only after `set of`/`family of`). An adjective
  before `family` is one of the family (`a locally finite family of closed subsets`). `A_i` is
  the member at `i` for any map of the scope from a type of the article (`subTm`), and
  `\bigcup_{i\in I}`, `\bigcap_{i\in I}` run over a set or over the elements of a type;
  `\bigcup\mathcal{A}` is the union over the members of a set of subsets.
- **Map entries of families of subsets.** `Elab.ensureMaps` reads the entries about maps
  between two types also for a family of subsets of the second (`.fn a (.fn b .prop)`), and
  the clause `$x$ is ADJ` reads them before it asks whether the words are the vocabulary's.
- **Verbs.** A verb clause that no definition of the article reads is read by a modifier of
  the vocabulary with the verb's words (`commutes with $v$`, `Elab`'s `verbTm`); `$f$ maps
  $A$ into $B$` by the modifier `maps $v$ into $v$` of maps between types of the article; `$a\mid
  b$` by the method `@dvd` of the element's type.
- Not yet: `$f$ and $g$ agree on $A$` (`Set.EqOn`, no grammatical reading), families indexed by
  `\mathbb{N}` or by a set of numbers (a sequence is read as before), `sup-independent`
  families (`iSupIndep`: no claim the reader reads; the constant is in segment A), the
  `Finset` rows (finite sets are read as finite subsets; `Finset` is their Lean form).

# Three types: modules over two rings of scalars (2026-12-06)

- `a module $M$ over $A$ and over $R$` (`Notation.andOver` writes `… over $A$ over $R$`): the
  noun's classes over its type are said over both (`Module A M`, `Module R M`); two
  structures of one class over different types are allowed.
- `Elab.typeRel` reads a relation of two types over each type of scalars of the first (a
  module over an algebra `A` and its ring `R`: over `R`), and `Elab.arith` takes the scalar
  multiple by the scalar's own type (`Elab.smulBy`).
- Entries: `compatible through $v$` (`IsScalarTower R A M`), `of commuting scalars over $v$`
  (`SMulCommClass R A M`). Not yet: `LieModule` (a Lie algebra over a ring with a module over
  both), three types of other kinds (`Function.Exact`, `Monovary`, `Set.image2`).

# Calculus over a field, agreement on a set, measure spaces (2026-12-07)

- `a normed space $E$ over $K$` (class 40 over a normed field); with a type after `over` the
  noun over a type is chosen before one of the same words without (`kindPhrase?`).
- Maps between normed spaces over the same field are read with the field as the third type
  (`ensureMaps`): `differentiable [at $v$ [within $v$]]`, `differentiable on $v$`, `analytic at
  $v$ [within $v$]`.
- `$f$ and $g$ agree on $A$` (`coincide on`), which the grammar reads as two clauses, is the
  relation `agrees with $v$ on $v$` of the two (`clauseTm`, `.both`).
- `measure space` (class `MeasureTheory.MeasureSpace`, segment A).
- Not added, and why: categories (309 stuck rows, 110k Mathlib uses: objects and morphisms
  `X ⟶ Y` are types that depend on terms, which `Ty` does not have); sizes that depend on a
  number (`Fin n`, 80 rows: the same); bundled-map classes (54 rows: Lean's bookkeeping of
  maps, no words of their own); `Finset` (150 rows: a finite set is read as a finite subset,
  `Set.Finite`); measures, kernels and random variables as objects (38 rows, mostly auxiliary).

# After the capabilities: first rows they open (2026-12-07)

- `Elab.ensureMaps` reads the entries about maps with a third type for the scalars of either
  type (a family `ι → V` of vectors over `K`; a map from a field `K` to a normed space over
  it is of two types, with `clsOver 40 P Q`).
- 13 rows done in tests/GapMaps4. 62 classes of bundled maps and of set-like types and 13
  `Finset` rows whose sets are read are `skip` now.
- A map `K → E` from a normed field is not `differentiable at $x$` in the vocabulary's sense
  (that entry wants both spaces normed over a third type): `K` as a normed space over itself
  is no class of the binder. An entry at `[cls 145, cls 26 Q, clsOver 40 P Q]` would read it.
- Still stuck by kind: categories and quivers (types of arrows), `Fin n` and other types that
  depend on terms; bundles and manifolds (families of types); two maps from a third type
  (`Monovary`); classes with a number or an element as a parameter (`PerfectRing R p`,
  `IsLocalization.Away x S`); the continuous functional calculus (a predicate as a class
  argument); permutations and other bundled objects (`Equiv.Perm`); computability.

# Indexed sorts: categories (branch `dependent-types`, 2026-12-07)

- A sort may be indexed by terms: the morphisms of a category are one sort of the reader
  (`ArrowsOf C`), and a binder of that sort with its guards (`withsource $X$ withtarget $Y$`,
  constants of the roles `guard` and `guard2`) is translated to a binder at `X ⟶ Y`
  (`Translate.guardType`). Constants of the role `indexed` (composition, `Mono`, `Epi`,
  `IsIso`) take their implicit objects by unification (`Translate.applyArg`, `atTypes`).
- `$f\colon X\to Y$` is read as a morphism where `X` and `Y` are elements of a type of the
  article (`Doc.nounPhrase`); between sets and types it is a map as before.
- The reader does not check sources and targets: `$g\circ f$` with the wrong ends is a Lean
  error of the statement.
- `$C$ has pullbacks` is `$C$ is with pullbacks` (`Notation.hasWith`: every `with …` word of
  the vocabulary about a type).
- A class whose fields are types is in `Type 1`: ModelsCheck states the classes at `Type _`.
- 22 rows done (tests/GapCategories, tests/GapCategoryClasses). Next: objects built from
  objects (products, biproducts, tensor), properties of objects (zero, projective, injective),
  further classes, then functors (a sort `functor from $C$ to $D$` with its action on objects
  and on morphisms) and natural transformations.
- `Fin n`: the same mechanism would bind `i : Fin n` for `i\in\{0,\ldots,n-1\}`; its rows
  are Lean's bookkeeping of indices and have no words of their own.
- Second batch (tests/GapCategoryObjects, 30 rows): objects built from objects, properties
  of objects, 17 more classes. A class is bound after the classes of the same type that it
  needs, whatever the order of the adjectives (`a symmetric monoidal category`,
  `Translate.needsFirst`). An adjective with `or` in it is read as two (`filtered or empty`):
  such a word is hyphenated, `filtered-or-empty`.
- Third batch (tests/GapCategoryClasses2 to 5, 94 rows): 81 further properties of a category
  and 13 of an object, each with its phrase. A class with a universe of its own beside those
  of the category (`LocallySmall.{w}`, `HasProducts.{w}`) is stated at the universe of the
  category, by an abbreviation in `TypesModel` (`LocallySmallOf`); 9 `…OfSize` classes, whose
  parameter is that universe, are `skip`. A phrase that begins with another phrase of the
  same kind is not read past it (`with products distributing …` after `with products`).
- Fourth batch (tests/GapCategoryObjects2 to 4, 54 rows): groupoids, rigid, Markov and model
  categories; chosen objects (`the chosen separator of $C$`, `the subobject classifier of
  $C$`); relations of two objects (`linked to $Y$ through a zigzag`, `with a binary product
  with $Y$`); projective and injective dimensions; families of objects (`the coproduct of the
  members of $X$`, `with a coproduct`, `hom-orthogonal`); limits of a shape (`with limits of
  shape $J$`). A family of elements is read as a map of its indices from its binder on
  (`Doc.nounPhrase`), so that the notions about maps apply to it.
- Still stuck among the categories (about 90 rows): structures on an object (`MonObj X`,
  `GrpObj X`, duals), categories over a second type with data (`HasShift`, `Linear`,
  enriched categories, actions), bicategories, concrete categories, triangulated categories.
  Functors and natural transformations have no rows of their own in the ledger.

# After the categories: batches by kind of row (2026-12-07)

- Calculus over a normed field (tests/GapCalculus2, 16 rows): meromorphic normal form,
  trailing coefficient, `dslope`, order of vanishing; continuously polynomial maps, line
  derivatives, symmetric second derivatives. 16 notation classes and auxiliary
  constructions of single proofs are `skip`.
- Families of elements (tests/GapFamilies2, 7 rows): algebraically independent,
  transcendence bases, orthogonal idempotents, convex independence, `MinimalFor`.
- Sets of subsets (tests/GapSetSystems, 16 rows): partitions, algebras of sets, compact
  systems, the generated sigma-algebra, topology, Dynkin system and filter as predicates
  of a subset, the irreducible components of a space.
- Finite subsets (tests/GapFiniteSets, 12 rows): a `Finset` operation is stated of a finite
  subset through `Leanify.Types.finsetOf` (the finite set of its elements, empty where the
  subset is infinite): infimum and supremum over a finite set, gcd, energies, convolutions.
  21 rows that convert between the two or take a proof as an argument are `skip`.
- The table of constants of the open segment is in two lists (`table1`, `table2`): one list
  literal of more than about 150 entries exceeds the recursion depth of the code generator.
  The segment is due to be closed.
- A notion whose first word is a word of the grammar is not read (`greatest …`, `number of
  …`, `largest …`, `set of …`, `collection of …`): the entries are `gcd of …`,
  `representation count of …`, `top member of …`, `irreducible-component system of …`.
- Relations and maps (tests/GapRelMaps1, GapRelMaps2, 25 rows): a set with a relation
  (`pairwise related by $\sim$`, `well-founded for`), semiconjugation, hemicontinuous
  set-valued maps (a family of subsets indexed by a space), measurable and continuous
  additive translations, and two maps from one type (`monovarying along $g$`): the entries
  that name a second map from the domain of a map are read with the target of the other as
  the third type (`Elab.ensureMaps`).
- The index type of a family is the type of that name in scope, not the first type of that
  name in the article (`Doc.nounPhrase`, `Elab` for `\bigcup_{i\in I}`).
- Not read: a modifier whose subject is a map of a type to itself (`Function.Commute`), and
  an entry of three types without classes, which is read twice (`Function.FactorsThrough`).
- Single rows (tests/GapMixed5, GapOverTypes, GapGradients, 19 rows): the line derivative,
  decomposition monoids, cliques of a size, unique products, exponents of a polynomial,
  Birkhoff sums; graded orders with their grade, linear, shifted and enriched categories
  (classes over a second type, bound by a noun `… over $O$`); gradients on a real Hilbert
  space. A noun of types with `with` in it is not read (`graded order with …`): the nouns
  are `min-graded order`, `shifted category`.
- The open segment was closed as `SegA4` (149 classes, 200 constants) and a new `SegA`
  opened at `K0 = 830`, `C0 = 951`. An entry of the new segment that needs a class of the
  closed one names it `SegA4.K0 + n` (a category is `SegA4.K0 + 3`).
- Charted spaces, quivers, number parameters (tests/GapQuivers, 15 rows): `a charted space
  $M$ over $H$`; `a quiver`, `thin`, `with reverse`, `arborescent`, `strongly connected`,
  `reachable by a path from $a$`; `a commutative ring with bijective power map of exponent
  $n$` (`PerfectRing R p`), the Fermat equation at an exponent. A modifier of a type with a
  number is read in the binder, not as a predicate (`Let $R$ be a ring of …`), and its
  phrase begins with `of` or `with`.
- 49 rows about `Fin n` (tuples and their indices: `Fin.cons`, `Fin.succAbove`,
  `Matrix.vecHead`, …) are `skip`: Lean's bookkeeping, no words of their own.
- Rows that had not been tried (tests/GapUntried, 14 rows): real convex spaces
  (`Convexity.ConvexSpace ℝ X`, with affine maps, convex combinations of two points by a
  weight, star-shaped sets, convex distances), sl2 triples, the relations generated by a
  relation (`RingQuot.Rel`, `ConGen.Rel`), forward differences, translates, the conjugate
  negation, the period under an additive action.
- Single rows (tests/GapMixed6, 6 rows): maps that preserve divisibility, similar and
  congruent families (two families from one type of indices), points of a period, the set
  fixed by an element, strongly concave functions.
- Not read: a modifier of a type with a number whose entry is of two types
  (`MulAction.IsMultiplyPretransitive G α n`: the group is not found from the binder).
- What is left (873 stuck, 60 untried), by what it would take: structures on an object of
  a category and bicategories; families of types (`(i : ι) → M i`: graded structures,
  `Set.pi`, bundles); relations between two types as objects; maps of a type to itself as
  the subject of a modifier; families of maps (equicontinuity, uniform sums); `Finset` of
  `Finset`s and sets of pairs; permutations, computability, measures and kernels as
  objects; classes over three types (Lie modules); the continuous functional calculus.

# The capabilities that were left (2026-12-07)

- A relation between two types is bound by `Let $R$ be a relation from $X$ to $Y$.`
  (`Doc.nounPhrase`; the grammar writes it as the signature `$R\colon X\to Y$`). It has
  the type of a family of subsets of `Y` indexed by `X`, and the words about either are
  read of it: `left-total`, `biunique`, `the upper polar of $A$ under $R$`,
  `semicontinuous as a relation`.
- A family of maps is bound by `Let $(f_i)_{i\in I}$ be a family of maps from $X$ to $Y$.`
  The entries written for three types `ι → X → α` are read at the three
  (`Elab.ensureMapFamily`): `equicontinuous`, `uniformly equicontinuous`, the uniform and
  locally uniform sums and products. A map of two arguments is such a family.
- A map of a type to itself is the subject of a modifier (`$f$ is composition-commuting
  along $g$`); what failed before was the word `with` after the participle. A bijective map
  of a type to itself is a permutation of Mathlib through `Leanify.Types.permOf` (the
  identity for a map that is not bijective): `cycle-equivalent`, `permutation-disjoint`,
  `cyclic on $A$`, `three-cyclic`, `the moved set of $f$`.
- A structure on an object of a category is said as a noun of the object, and means that
  some such structure exists: `$X$ is a monoid object` is `Nonempty (MonObj X)`.
  Bicategories, categories acted on by a monoidal category.
- A graded family of subobjects is a family of subsets; the entry says that the additive
  submonoids with these elements are graded (`multiplicatively graded`, `ring-grading`,
  `decomposing`, `homogeneous at $a$`). A family of types is read where it is constant
  (`$f$ is selecting from $A$ on $J$` is `f ∈ Set.pi J A`).
- A set of pairs is a relation: `the off-diagonal relation of $A$`, `corner-free`.
- A class is bound after a class that gives one it needs (`a braided cartesian category`).
- 73 rows done (tests/GapStructured1, GapStructured2, GapRelFam1, GapRelFam2).


- Two maps one after the other (`f\colon X\to Y`, `g\colon Y\to Z`) have the entries for
  three types at the three (`Elab.ensureMaps`): `exact before $g$`. A map of two arguments
  is a family of maps: `jointly injective`, `jointly computable`,
  `the joint image of $A$ and $B$ under $f$`. Computability is said of maps and subsets of
  `primcodable set`s.
- A set of finite subsets of a finite type is Mathlib's `Finset (Finset α)` through
  `Leanify.Types.finsetsOf` and back through `setsOf`: `the shadow of $\mathcal{A}$`,
  `the upper shadow`, `the shatterer`, `the slice of $\mathcal{A}$ at size $n$`,
  `shattered by $\mathcal{A}$`.
- An object that Mathlib defines from a proof (`Set.Nonempty.some`, `Function.surjInv`,
  `Set.IsWF.min`, `Function.argminOn`, `ContractingWith.fixedPoint`) is an entry without the
  proof: the object where the hypothesis holds and an arbitrary element of a nonempty type
  where it fails.

- A set of maps between two types is bound by `Let $F$ be a set of maps from $X$ to $Y$.`
  (`Doc.nounPhrase`; its type is `(X → Y) → Prop`, and the entries of two types are read between
  the two, `Elab.ensureMaps`): `equicontinuous`, `uniformly equicontinuous`, `point-separating`,
  `the value set of $F$ on $A$` (`Set.Equicontinuous` …, `Set.SeparatesPoints`, `Set.seq`;
  tests/GapSetsOfMaps). What had failed (2026-12-08) was not the binder: the letters after `from`
  and `to` of a set or family of maps were counted as variables that the phrase binds
  (`Doc.withoutSlotArgs`), so the binder was put BEFORE the types of the result that it is about,
  and every claim bound these types once more inside. A family indexed by a third type escaped
  only because its index made the binder late. Not read: `for every set $F$ of maps from $X$
  to $Y$` (the variable before `of`), a set of maps into `ℝ`.
- A family of maps of a type to itself (`ι → X → X`) also reads the entries of two types at the
  indices and the type (`Elab.ensureMapFamily`), for entries of the type `P ⟶ (Q ⟶ Q)`. None is
  in the table yet: `IsInvariant` and `IsForwardInvariant` need `Mathlib.Dynamics.Flow`.

- A measure is bound on a measurable space (`Let $\mu$ be a measure on $X$.`, Mathlib
  `MeasureTheory.Measure`); entries with one measure also exist for `volume` on a measure space.
  Not yet read: kernels, families of real functions `(f_i)_{i\in I}` on a type, functions
  `ℕ → ℂ` and `ℕ → ℝ` as arguments of entries without a type (L-series, sieves), vectors `Fin n → ℂ`.
- A class of three types is said as a relation of types where each type is bound by itself
  (`IsIntegralClosure`, `IsNormalClosure`, `VAddAssocClass`). Not yet read: one type bound with
  two different classes over two other types (`LieModule R L M`, `IsGaloisGroup`,
  `Algebra.IsInvariant`, `SlashAction`): a noun of types has one `over` complement.
- `SegA.table` is `table1 ++ table2` (a list literal of more than about 200 rows is too deep
  for the code generator); new rows go to `table2`.
- The gate builds all certificates in one `lake build` (24 min instead of 48 on two cores).

- A class over another type is ordered after the classes of its own type that it needs
  (`Translate.needsFirst`: `a tensor-linear monoidal linear category over $R$`).
- Not yet read: relations of four morphisms (`CommSq.HasLift`, `IsPushout.IsVanKampen`) need the
  role `indexed` in the open segment (the list exists only as `SegA4.indexed`).

# Round 2 of the drafted batches (2026-12-08)

Read now: families and sequences of sets (`Set.accumulate`, `disjointed`, `memPartition`), filter
bases as families, set-valued maps as relations, chosen countable bases, CW complexes
(`Nonempty (…)`), normed modules, covering maps, low-degree cocycles, matrices of size two,
unique differentiability, integral curves, Freiman homomorphisms, incidence line sets
(`Membership` as a class over the points). `SegA.table` is kept in chunks of 100 rows
(`/tmp/probe/rechunk.py` in the session; the layout is `table1 ++ … ++ tableN`).

Drafted in that round and withdrawn, read since (tests/GapWithdrawn, tests/GapTwoOver); what
was wrong, as rules for the next entries:
- The entries of two types are read at a pair `(a, b)` only where the article reads a map, a
  family or a relation from `a` to `b`, or binds `a` over `b` (`Elab.ensureMaps`): of a module
  `M` over `R` the pair is `(M, R)`, of a map `f\colon E\to X` it is `(E, X)`. An entry said
  of an element of the *second* type (a scalar, a point of the target) is written with the
  subject's type `Q` and its constant at the swapped types, `.constAt (C0 + n) [Q, P]`, where
  the constant's first type is the scalars (`$c$ is scalar-regular on $M$`, `annihilating on`,
  `jointly annihilating on`, `translation-regular on`, `l-projecting on`, `m-projecting on`,
  `$f$ is split-generating in $L$`, `$x$ is localization-defining for $S$`, `the localization
  inverse of $x$ in $S$`, `$x$ is evenly covered under $f$`). The type in the slot is its whole
  set (`SP`), and it says which pair is meant.
- A modifier whose subject names one of the two types only is read at every pair with that
  type (a ring with two modules over it); `Doc.vocabPredicate` takes, of several meanings of
  one field with the words, the one whose variables the formulas fit, as a notion always did
  (`theMeaningBy`). So one phrase may have an entry of one type and one of two (`$A$ is
  many-one reducible to $B$` of subsets of one primcodable set or of two, `$x$ is supported by
  $A$`, `the product relation of $A$ and $B$`).
- Of three types the triple is `(a, b, s)` for a map `a → b` and the scalars `s` of one of
  them, or the target of a second map from `a` (`Elab.ensureMaps`): `Module.IsTrivialRelation`
  is `.constAt … [P, .par 2, Q]` for `f\colon I\to R`, `x\colon I\to M`; `homeomorphically
  trivial of fibre $F$` is read where the article reads a map from the total space into `F`.
- Where no map between two sets is read, an entry of the two is not read: the test sentences
  bind one (`Let $f\colon X\to Y$ be a map.` before `$A$ is one-one reducible to $B$`, `the
  product relation of $A$ and $B$`, `the unit-padded placement at $i$ of $f(i)$ along $i$`, `$y$
  is supported by $A$` of two action sets). Not done: reading the pair from the types of the
  subject and of the formula in the slot.
- A relation of a type to a set without classes names the set as its whole set
  (`CountableOrCountablyGenerated`: the constant is `SQ ⟶ .prop`, the modifier of types applies
  it to `.lam Q .tt .tt`), so that the model names both types.
- The types of one article are shared by its results: a letter bound again with the same
  classes is the same type, and the pairs read in one lemma are read in the next. A sentence is
  tried in an article of its own.
- `Then the NOTION through $x$ and $y$ … equals …` is not read at the start of a claim; `the
  degree of the line polynomial through $x$ and $y$ of slope $c$` is.
A modifier or notion whose constant needs a class of the second type must be written with
`kk1`/`kk2` (`[P, Q]`), also where its own type names only `P`.

# One type with two classes over two other types (2026-12-08)

Read now: a second noun over another type after `and a` (`Let $M$ be a module over $R$ and a Lie
ring module over $L$.`, `Let $B$ be a commutative algebra over $A$ and a commutative action ring
over $G$.`; `Grammar` keeps the second noun in the phrase of the binder, `Doc.kindPhrase?` reads it
with its own other type). The classes of three types are relations of types with `kindRel … true`
at `[P, Q, .par 2]` (`LieModule`, its dependants, `IsLieTower`, `IsGaloisGroup`,
`Algebra.IsInvariant`); a property over one of two other types is read over the one that fits
(`$M$ is free`). A noun of types with `with` in its name is read before `over`
(`an act with zero over $M$`), and the other type may be a Greek letter (`over $\Gamma$`).
tests/GapTwoOver.

Not read:
- `SlashAction β G α`: one class that names two other types (`TyCon.args` has one `par 1`), not
  two classes; and `Mathlib.NumberTheory.ModularForms.SlashActions` cannot be imported from the
  shared build (its `.olean.private` is missing).
- (read since, tests/GapWithdrawn: a modifier of an element of the second type with the first type
  in a slot, type `Q` with a slot `SP`, is the one that the slot fits where the article binds two
  such modules; `LieModule.IsRegular` stays the notion `the Lie-regular locus of $M$`.)
- the bracket `[x,m]` of an element of a Lie algebra with an element of a Lie ring module, and a
  first noun with its other type before it (`an $R$-module and a Lie ring module over $L$`).


# Round 4, batch K (2026-12-08): entries without a type, real functions on a type, a number over another type, a matrix and a map

Read now (tests/GapRoundFourB1 … B5):
- An entry without a type parameter (numbers, sequences `ℕ → ℝ`, `ℕ → ℂ`, functions of the complex
  plane alone) is read as it stands in every article of the field: `Types.Segments.closedMods` and
  `closedNotions` are the modifiers and notions of the segments whose types and terms name no
  `par`, and they are the `mods` and `notions` of the vocabulary beside `generic`
  (`Vocab.instancesFor` reads an entry only at a type that it names). `the L-series of $f$ at
  $s$`, `l-series-summable at $s$`, `the Kullback-Leibler function at $x$`, `pythagorean for the
  legs $x$ and $y$`, `the common gcd of $A$`. The complex ones need `vocab={types,complex}`
  (the formulas of `ℂ` are the field `complex`'s); the test article of them is created by the
  generator's library with that vocabulary and `import Leanify.Library.ComplexModel`.
- A family and a set of real functions on a type: `Let $(f_i)_{i\in I}$ be a family of maps from
  $X$ to $\mathbb{R}$.`, `Let $F$ be a set of maps from $X$ to $\mathbb{R}$.` (`Doc.nounPhrase`).
  The family has the entries of three types at `(I, X, ℝ)` (`equicontinuous`) and the entries of
  two types written `P ⟶ Q ⟶ .real` at `(I, X)` (`Elab.ensureMapFamily`): `the upper crossing time
  of $f$ between $a$ and $b$ before $j$ of index $n$ at $x$`. `InfSet`/`OrderBot` are no classes of
  the vocabulary: these entries ask for a conditionally complete linear order with a least element.
- A modifier with a number after a noun over another type (`a commutative algebra $B$ over $A$ of
  cyclotomic level $n$`, `an additive action set over $G$ of additive pretransitivity degree $n$`):
  the constant of a `kindNum` may be at `[P, Q]`; `Doc.kindPhrase?` puts the other type in its
  statement and counts the classes that the other type was bound with. This is what
  `MulAction.IsMultiplyPretransitive` and `IsMultiplyPreprimitive` were stuck on.
- A matrix and a map: the entries about square matrices written for three types are read for a
  map `a → b` with every other type as the third, at `[a, c, b]` (a map of the coefficients:
  `the entrywise image of $A$ under $f$`, `Matrix.map`) and `[c, b, a]` (a map of index sets:
  `the reindexing of $A$ along $e$`, `Matrix.submatrix A e e`); `Vocab.pairMapsAt`, called where
  a map is read and where a type is bound after it.
- A class of Mathlib that the vocabulary has for another kind of type is said through an
  abbreviation that is a class of its own (`Leanify.Types.IsOrderedCommGroupOf`: `IsOrderedMonoid`
  of a commutative group; `RatModuleOf`: `Module ℚ A`, the rationals being no type of an article).
- A wrapper whose classes overlap (`Field` and `IsStrictOrderedRing`, `IsDomain` and
  `UniqueFactorizationMonoid`) fails the linter of ModelsCheck: the second is stated inside
  (`∃ _ : IsStrictOrderedRing α, …`, `if h : IsDomain A then … else 0`).

Not read (diagnosed, not done):
- `Let $M$ be the <notion>` of a matrix over the polynomial ring or of a polynomial (state a
  property: `the degree of the … equals …`); a family of sets of subsets (`piiUnionInter`); a
  sequence of maps into `ℝ` (`upcrossingStrat`); a family of maps indexed by `ℚ`.
- rectangular matrices, matrices over `ℤ`/`ℚ` and indexed by `Fin n` (the Cartan matrices are said
  by their entries only: `the cartan entry of type e of rank $n$ at $i$ and $j$`).
- kernels: no row of this batch needed them. A kernel can probably be bound like a square matrix
  (a class with `pairs := true`, `args := [.par 1]`, a noun with `arg` and `arg2`), not tried.
- when the open segment is closed, nothing has to be done for the entries without a type: the
  lists are filters of `Segments.mods` and `Segments.notions`.


# Round 5, batch N (2026-12-08): entries of four types, a class naming two other types, products in entries, more binders

Read now (tests/GapMoreBinders1 … 3):
- An entry of four types (`par 3`) is read at a quadruple in three cases (`Vocab.foursAt`, called from
  `Elab.ensureMaps` and `Elab.ensureMapFamily`; only the entries in which `par 3` occurs are looked at):
  two maps between four different types, `$f\colon X\to Y$` and `$g\colon Z\to W$`, at `[X, Y, Z, W]` and
  `[Z, W, X, Y]` (a relation from `X` to `Z` and a family of subsets are maps here: `the pushforward
  relation of $R$ along $f$ and $g$`, `relation-lifting to $g$ under $R$ and $S$`, `$B$ is scalar-graded
  under $A$`, `bracket-graded under`, `module-filtration-forming over $D$ along $A$ and $B$`); two maps
  from one type into two types over the same scalars, at `[I, M, N, R]` (`$m$ is trivially vanishing
  against $n$`); a family of maps whose indices, domain and target are over the same scalars, at
  `[E, F, G, R]` (`$f$ is jointly bilinear`). The type order of the entry is the order of these lists.
- A relation of four morphisms of a category is an entry of one type whose constant has the role
  `indexed` (`SegA.indexed`, beside `SegA4.indexed`: the model check states such a constant without its
  type, since its Lean meaning takes the objects as implicit arguments): `$i$ is lift-admitting against
  $p$ along $f$ and $g$`, `$h$ is van-kampen-glued beside $i$ over $f$ and $g$`. The proof of the square
  that Mathlib asks for is stated inside (`∃ sq : CommSq f i p g, sq.HasLift`).
- One class that names two other types (`TyCon.args := [.par 2, .par 1]`, `SlashAction β G α`) is bound by
  a noun over both: `Let $A$ be a slash-acted additive monoid over $G$ and over $W$.` (`Doc.kindPhrase?`:
  the type after the first `over` is `par 1`, the one after the second `par 2`; for a class with `par 1`
  alone the second `over` still says the same class over the other type). The entries of three types are
  read at `[A, G, W]` (`Elab.ensureOverTwo`): `the slash of $a$ by $g$ in weight $k$`. What the class asks
  of the other types (`argNeeds`) is not checked by the reader for such a class; Lean does.
- A product of two types is a type of the article with the class `Pairs a b P` (class 133), so an entry
  names it by that class in the needs of its constant: of two different factors at `[P, a, b]` (three
  types; the projections are maps, so the triple is read where the product is written), of a product
  `a × a` at `[P, a]`, of a map from `a × a` into a type over `a` at `[P, target, a]`. The wrapper takes
  `[Pairs α β γ]` and goes through `fstOf`, `sndOf`, `pairOf`; in the Lean statement the type is `α × β`.
  `box-adjacent to $q$ along $G$ and $H$`, `the game sum of $R$ and $S$`, `jordan-holder-isomorphic to`,
  `a two-cocycle`, `the right product extension of $e$ at $a$`, `multicoequalizing for $u$ along $v$`,
  `the picard iterate of $f$ along $\alpha$ from $s$ and $x$ at $t$` (a map of `\mathbb{R}\times E`).
  A function of a type and the rational numbers is said of a map of `X\times\mathbb{R}`, at the rational
  numbers (`rational-cdf-measurable`, `rational-stieltjes for $f$`).
- `Let $(C_i)_{i\in I}$ be a family of sets of subsets of $X$.` (`Doc.nounPhrase`; the entries of two
  types are read at the indices and `X`: `the union-intersection system of $C$ on $S$`), and
  `Let $(f_n)_{n\ge0}$ be a sequence of maps from $X$ to $\mathbb{R}$.` or `… from $X$ to $Y$.` (a map of the
  numbers into the maps, meant at the natural numbers: `the upcrossing strategy of $f$ …`, `the termwise
  total of $p$ against $f$`).

Not read (diagnosed, not done):
- a graph, a matrix or a polynomial that a notion gives, bound by `Let` or put in a slot (`Let $K$ be the
  box product of $G$ and $H$`, `adjacent to $q$ in the box product of …`): the box product is said by its
  adjacency. A family whose letter is a command (`(\mathcal{A}_i)_{i\in I}`).
- matrices indexed by a product (`Matrix.kronecker`, `blockDiagonal`, `blockDiag`, `vec`): the product
  of two finite index sets has no `Fintype`/`DecidableEq` from its factors (`Elab.inducedOnProduct` has
  no entry for them, and `Vocab.pairsAt` reads matrices only over a type with these classes), and the
  entry is one of four types `[R, I, J, P]` that no map triggers.
- `Algebra.IsPushout R S R' S'`: a relation of four types said of one type bound over three others with
  two scalar towers; `Doc.kindRelation` reads one other type after the words, `Elab.typeRel` one type of
  scalars.
- `Module.Oriented R M ι`: the class is data (a chosen orientation) and nothing is said with it yet; it
  could be bound as `SlashAction` is, through an abbreviation with `M` last.


# Round 5, batch L (2026-12-08): families of types that are truly dependent

Read now (tests/GapDependentFamilies1, 2), without a change of the type language (`Ty` has no type that depends on an element):
- A family `(M_i)_{i∈I}` of types is ONE type of the article, the disjoint union `M` of the family, bound over the type `I` of the
  indices by a class of the model, `Leanify.Types.TypeFamilyOf I M` (the family `fam : I → Type` and `equiv : M ≃ Σ i, fam i`).
  Every family `A : I → Type` is an instance with `fam = A` by definition (`sigmaTypeFamily`), so a statement about every type with
  the class is a statement about every family; nothing is restricted to families of subsets of one type. The structures at every
  index (`∀ i, AddCommMonoid (A i)`: `AddCommMonoidFamilyOf`, `AddCommGroupFamilyOf`, `TopFamilyOf`, `RealModuleFamilyOf`,
  `InnerProductFamilyOf`) and Mathlib's graded structures (`GMulOf` … `GCommRingOf`, `RiemannianBundleOf`: one field `str`) are
  classes over `I` on `M`, so the reader binds them as any noun of types over another type: `Let $A$ be a type-graded semiring over
  $I$.` The elements of `M` are Mathlib's homogeneous elements (`GradedMonoid A`), and the operations are those of `GradedMonoid A`
  carried along `equiv` (`the graded product of $x$ and $y$`, `GradedMonoid.GMul.mul`).
- `Let $(M_i)_{i\in I}$ be a family of additive commutative monoids.` (`Doc.nounPhrase`): where the words after `family of` with
  `fibred` before them are the plural of a noun of types over another type (`fibred additive commutative monoids`), the binder is
  that noun over the indices. `$M_i$` (`Elab.subTm`) is the notion `the fibre of $M$ over $i$` of the vocabulary at the two types,
  read where the letter is a type and the symbol had no meaning. Both act only where a sentence was not read before.
- A structure that names two families, or a family and another type (`GSMul A M`, `Gmodule A M`, `GAlgebra R A`, `FiberBundle F E`,
  `VectorBundle ℝ F E`, `IsContinuousRiemannianBundle F E`), cannot be a class over one other type (`TyCon.args` has one `par 1`,
  and the line of ModelsCheck for a class states it from the classes of the two types alone). It is a relation of types
  (`kindRel … true` at `[P, Q, .par 2]`, the indices or the base as the third type, found as the type that the subject is over):
  `$M$ is graded-modular under $A$`, `$E$ is fibre-bundled of fibre $F$`. A relation says that there IS such a structure
  (`Nonempty`), so the operation of the structure (`GradedMonoid.GSMul.smul`, `FiberBundle.extend`) has no entry.
- The topology of the total space of a bundle is the topology of the type `M`, carried to `Bundle.TotalSpace F E` along the
  identification (`totalSpaceTopologyOf`); the vector bundles are over `ℝ`.
- Two families from one index type, the second into a module over the ring of the first, are read at the triple (indices, module,
  ring): `SetLike.GradedSMul` is `.constAt … [P, Q, .par 2]` with the family of the ring of the type `P ⟶ (.par 2 ⟶ .prop)`
  (`$A$ is graded-acting on $B$`).

Not read (diagnosed, not done):
- `$M_i$` as the subject of a sentence (`$E_b$ is closed`: bind `the fibre of $E$ over $b$` first), a topology or an addition on
  one member (the members are sets of elements of `M`, not types of the article: `$x+y$` for `$x,y\in M_i$` has no meaning).
  This is what a type depending on an element (`Ty` with a term in it) would give; cost: `Ty` is `DecidableEq` data used by every
  module, and a term in it needs de Bruijn shifting through `Ty.instPars`, `Tm.shift`, `Translate.tyExpr` and the audit.
- The product `Π i, M i` as a type (sets of its subsets: `MeasureTheory.measurableCylinders`, `closedCompactCylinders`,
  `squareCylinders`; maps on it: `DependsOn`; `Function.prod`). A single element is a map `$s\colon I\to M$` that is `choosing`.
- A family indexed by the natural numbers (`PiNat.longestPrefix`, `shortestPrefixDiff`): the indices are a type of the article.
- Two families with two index types and an action of the one on the other (`VAdd ιA ιM`: four types), the general form of
  `GSMul`, `GMulAction`, `Gmodule`, `SetLike.GradedSMul`, `SetLike.GradedBracket`, `IsModuleFiltration`; a map between two spaces
  with a family (`Topology.ContinuousGeneratedBy`: four types); vector bundles over a field of the article (four types).



# Round 5, batch M (2026-12-08): tuples and matrices indexed by numbers or over fixed number types

Read now (tests/GapTuplesMatrices1 … 3, the third with `vocab={types,complex}`):
- A matrix that is not square is a family of maps: `Let $A$ be an $I\times J$ matrix over $R$.` is
  read as `a family of maps from $J$ to $R$ indexed by $I$` (type `I → J → R`, which is Mathlib's
  `Matrix I J R`; `Doc.Notation.matrixRect`, tried only where the sentence is not read otherwise). A
  side that is a number is the finite index set with that many elements that `an $n\times n$ matrix
  over $R$` binds (`\@I…`; `Doc.nounPhrase` takes such a name after `from` and `indexed by`). Over
  `\mathbb{R}` the matrix is a family too, also with equal sides. The entries about it are written
  for three types `[P, Q, .par 2]` (rows, columns, entries) with the type `P ⟶ Q ⟶ .par 2`
  (`Elab.ensureMapFamily`), over the numbers for two (`P ⟶ Q ⟶ .real` at `[P, Q]`) or one
  (`P ⟶ P ⟶ .real`). `Let $B$ be the NOTION` of such a type is read (the entries are equal).
- Mathlib's matrices indexed by `Fin n` are said of a finite totally ordered index set, along the
  increasing bijection `Fintype.orderIsoFinOfCardEq` (`Matrix.vandermonde`, `projVandermonde`,
  `rectVandermonde`; `Polynomial.sylvester`, `sylvesterDeriv` where the set has the right number of
  elements, the zero matrix otherwise). The needs are `[cls 11, cls 182 Q, cls 34 Q]`: the decidable
  equality is the one of the order (a wrapper with `DecidableEq` and `LinearOrder` fails the linter).
- Matrices over `ℤ` and `ℚ` are real matrices with such entries: the entry says that a matrix of
  integers (rationals) with these entries exists and has the property (`Matrix.IsFiniteCartan`,
  `IsSimplyLaced`), or takes the notion of it and `0` otherwise (`Matrix.den`, `Matrix.num`).
- Tuples `Fin n → ℕ` are maps of a finite index set into the numbers; a finite set of tuples of
  Mathlib is a property of such a map, along `Fintype.equivFin` (`Finset.Nat.antidiagonalTuple`,
  `Nat.finMulAntidiag`, `Behrend.box`, `Behrend.sphere`: all invariant under permutations of the
  indices). A function of the tuples `Fin 2 → D` is a family of maps of `D` indexed by `D`
  (`Function.HasMaxCutPropertyAt`). `torusMap` is said coordinate by coordinate.
- A noun of the segments without a type parameter is read as it stands (`Segments.closedNouns`):
  `a complex-coefficient polynomial` is a `Polynomial ℂ` (`the mahler measure of $p$`). `complex
  polynomial` is the field `complex`'s noun (a polynomial function), so the two fields together
  would give it two meanings.
- A sequence of digits `ℕ → Fin b` is a sequence of numbers taken modulo `b` (`Real.ofDigits`).

Not read (diagnosed, not done):
- a map on tuples, `f : (I → ℂ) → E` (`torusIntegral`, `TorusIntegrable`): `\mathbb{C}^I` is no
  domain of a signature, and the noun `map` has no instance at a type of maps; `Doc.domainOf` and
  `instancesFor` would have to take function types as types of the article.
- matrices indexed by a product of index sets (`Matrix.kronecker`, `kroneckerMap`, `vec`,
  `blockDiagonal`, `blockDiag`): two or three index types, the ring and the product types are four
  or more types (`Elab.ensureMaps` reads pairs and triples), and a product type is bound by the
  reader with a class of three types of its own.
- `Let $A$ and $B$ be $I\times J$ matrices over $R$.`, `for every $I\times J$ matrix $A$ over $R$`;
  a square matrix over `\mathbb{R}` as a `SqMatrix` (determinant, trace of a real matrix: `ℝ` is no
  type of a pair of `pairsAt`); a polynomial over `ℤ` as an object (the entry `unit trinomial` is
  said of a polynomial over a ring that is the image of one over `ℤ`).
- the product and the transpose of matrices that are not square have no entries yet (they are
  entries of three and four types: `(P ⟶ Q ⟶ Z) ⟶ Q ⟶ P ⟶ Z` is readable, the product is not).


# Round 6, batch P (2026-12-08): numbers, sequences of numbers, complex analysis, number-theoretic structures

Read now (tests/GapNumbersAnalysis1 … 3, the third with `vocab={types,complex}`):
- A function of the maps from a type of the article into the numbers, `ℂ` or a type of the article:
  `Let $G$ be a functional of maps from $X$ to $\mathbb{R}$ with values in $\mathbb{R}$.` binds
  `G : (X → ℝ) → ℝ` (`Doc.nounPhrase`, tried only where the words are no noun phrase; the values may
  be in a type of the article, `… from $I$ to $\mathbb{C}$ with values in $E$`, `(I → ℂ) → E`, and the
  entries of two types are then read at `[I, E]`). `diophantine` and `integer-polynomic` of such a
  functional (Mathlib `Dioph.DiophFn`, `IsPoly`, at its values on the tuples of natural numbers), `the
  torus integral of $G$ about $c$ of radii $r$`, `torus-integrable about $c$ of radii $r$` (tuples
  indexed by a finite index set along `Fintype.equivFin`, as `torusMap`).
- An article whose claims use entries without a type (`the counting function of $A$ at $n$`) and bind
  no type of the article now has its claims stated by the translator (`Doc.finish`: the flags
  `typedClaims`/`typedDefs` are set where a claim or definition uses a constant of the vocabulary's
  types, `Tm.typed`, also without `tyVars`); before, `#leanify_semantics` stopped with `a term about a
  type that the article binds is stated by the translator, not here` (round 4 only had such claims in
  articles that bound a type elsewhere).
- A structure without a type parameter as an object: `Let $s$ be a bounding sieve.` (the class
  `Leanify.Types.PBoundingSieveAt`, a constructor at a type that the vocabulary uses at `ℝ`, which is
  `BoundingSieve`; a class without an argument breaks ModelsCheck, whose check states each class at
  `α`). Its sums are notions of it (`the sifted sum of $s$`, `the main sum of $s$ against $f$`).
- Sets of natural numbers as sets of reals (`Nat.count`, `Nat.findGreatest`, `schnirelmannDensity`
  with the classical decidability, stated explicitly where a lemma asks for an instance:
  `@schnirelmannDensity_nonneg _ (Classical.decPred _)`), sequences of natural numbers as real sequences
  with natural values (`Nat.Primrec`, `SuccDiffBounded`), polynomials in two variables as
  `Polynomial (Polynomial R)` (`a bivariate polynomial over $R$`), a kernel as a measurable family
  of measures (`Let $(\kappa_t)_{t\in T}$ be a family of measures on $X$.`) for the argmin estimator.

Not read (diagnosed, not done):
- `LaurentSeries.Cauchy.coeff` (skipped: an auxiliary of the completion of `K⸨X⸩`); Laurent series
  as a type constructor with its X-adic uniform structure would be the first step.
- A notion of polynomial type after `Let` (`Let $q$ be the bivariate constant of $r$`) and nested
  notions of polynomial type in a slot (`the bivariate value of the bivariate constant of $r$ at $x$
  and $y$`) are not read; state the property (`If $p$ equals the bivariate constant of $r$, then …`).
- `Let $G$ be a functional of maps from $X$ to $\mathbb{R}$ into $\mathbb{R}$.`: the binder grammar
  (`Grammar`, the phrase after the variable) stops at `into` before a formula; the reader reads `with
  values in`.


# Round 6, batch R (2026-12-08): products of finite index sets, sets of choosing maps, classes naming two other types

Read now (tests/GapStructuralRest1, 2):
- A product of two finite index sets is a finite index set: `Elab.inducedOnProduct` finds the structures of a finite
  type and of decidable equality of the product from two constants of the role `product structure` (the list
  `SegA.productStructures`, each with the theorem of the model that says it of Lean's product, so the translator
  leaves the hypothesis out). Square matrices are then indexed by it: `Let $C$ be a square matrix over $R$ indexed
  by $I\times K$.`, `the trace of …`, `diagonal`.
- Entries of four types about a product (`Vocab.productFourEntries`: one of their constants needs the class of the
  product at `[par 1, par 2, par 0]`) are read when the product is bound, at `[P, a, b, s]` for each type `s` bound
  before it and for the real and complex numbers (`Elab.ensureProductFours`, from `Doc.newProduct`): `the kronecker
  product of $A$ and $B$`, `the kronecker map of $A$ and $B$ under $f$`, `the vectorization of $A$` (an $I\times J$
  matrix, with $J\times I$ written), `the diagonal block of $C$ at $k$`, `block-diagonal`, `the pairing of $f$ and
  $g$`. The product has to be written after the types it is used with (a type bound after the product is not looked at).
- A class that names two other types (`TyCon.args := [.par 2, .par 1]`, as `SlashAction`) now carries data the
  article uses: `an oriented module $M$ over $K$ and over $I$` (`Module.Oriented`, with `positively oriented`),
  `an additive fibre bundle $E$ over $B$ of $F$` (`FiberBundle`, with `the bundle extension of $v$`), `a graded-scaled
  fibred set $M$ over $I$ of $A$` (`GradedMonoid.GSMul`, with `the graded scalar multiple of $m$ by $a$`), `a
  topological bundled map space $F$ over $X$ and over $Y$` (`FunLike F X Y`). In such a phrase a class over `par 1`
  alone is said over the first other type only (`Doc.kindPhrase?`), and what a class needs over another type is over
  the first of the two. A statement about such a type (`$F$ is evaluation-continuous`, `pointwise evaluation-continuous`,
  `completely positive`) is read at the type and its two other types (the sentence reader, where the constant names
  `par 2`). ModelsCheck states what such a class asks of the other types of both (`GlossaryMain`).
- Sets of maps `$S$` from `$I$` to a family `$M$` over `$I$`, as sets of choosing maps (the product of the family):
  `measurably cylindrical` (with `Let $(M_i)_{i\in I}$ be a family of measurable spaces.`), `compactly cylindrical`,
  `square-cylindrical along $C$`, `determined by the coordinates in $J$`. The entries are of the two types `[I, M]`,
  read where a map of `I` into `M` is read (the test claims bind a choosing map; `Let $S$ be a set of maps from $I$
  to $M$.` alone does not read them).
- `$f$ is member-continuous along $S$` (`Topology.ContinuousGeneratedBy` of the members of a family that meet `S`, all of
  them for `S` the whole family `$X$`): four types, read by the rule of two maps between four types (the projection of
  the family onto its indices is one).
- `$p$ is equipartite-adjacent to $q$` (the complete equipartite graph on `Fin |I| × Fin |J|`, along the bijections
  `Fintype.equivFin`), `$h$ is algebra-pushout-glued beside $k$ over $f$ and $g$` (four maps of commutative rings that
  are ring homomorphisms with a pushout square), `$E$ is extended-norm-multiplicative over $K$`, `$R$ is regularly
  normed over $K$`, `quadratically nondegenerate` (a map that is a quadratic map), `$B$ is in the filter generated by
  $\mathcal{G}$ below the cardinality of $S$` (the cardinal is the number of elements of a subset `S` of another type).

Not read (diagnosed, not done):
- a family of matrices (`Matrix.blockDiagonal` of a family is said as the property `block-diagonal` of the matrix of
  its blocks); Kronecker products of rectangular matrices, or of matrices over three rings (`kroneckerMap` is said
  for square matrices over one ring with a map of two arguments of it).
- `Function.prod` and `DependsOn` are said of sets and maps of choosing maps: the pairing is a map into the product
  `M × N` of the two families as types, and `DependsOn` is said of the indicator of a set of choosing maps (a map from
  the product of a family into another type is not bound).


# Round 6, batch Q (2026-12-08): minimal vocabularies of whole theories

Read now (tests/GapTheories1, 2). The basic object of each theory is bound as a type of the article
with a class that carries the structure (as `ChartedSpace H M` carries an atlas); a structure of
Mathlib that is data is a class of the model (`Leanify.Types.Q…`) whose one field is that structure,
so a statement about every type with the class is one about every such structure:
- manifolds: `Let $H$ be a model space with corners over $E$` (`QCornerModel E H`: a model with
  corners `ModelWithCorners ℝ E H`, over a real normed space `E` of the article) and `a charted space
  $M$ over $H$`; the entries are read at `[M, H, E]` (the scalars of the scalars, `Elab.ensureMaps`):
  `the manifold boundary of $M$`, `the manifold interior of $M$` (`ModelWithCorners.boundary`,
  `interior`, over `ℝ`). The lifted properties of germs are said of a map between two charted spaces
  over ONE model space `H` and a `germ property on $H$` (a variable `(H → H) → Set H → H → Prop`):
  `chart-lifted within $S$ at $x$ for $T$`, `… on $S$ for $T$`, `… at $x$ for $T$`, `chart-lifted for
  $T$` (`ChartedSpace.LiftPropWithinAt` …; Mathlib's has two model spaces `H`, `H'`: four types).
- diffeology: `a plot` of a map from a `euclidean inner product space` (finite-dimensional real
  inner product space) to a diffeological space: the map read in the coordinates of the standard
  orthonormal basis is a plot (`Diffeology.IsPlot`; `DiffeologicalSpace.plots n` is the set of them).
- model theory: `language-compatible ring/field` (`FirstOrder.Ring.CompatibleRing`), `simple-graph
  structure` and `the structure graph on $V$` (`simpleGraphOfStructure`), `first-order structure`
  (a type with a language `Language.{0,0}` and a structure for it, both chosen in the class) and
  `definable-meeting` subsets (`MeetsDefinable`). The language itself is no object of the article.
- Witt vectors by the sequences of their coefficients in a ring of prime characteristic (the
  prime is `ringChar k`): `the witt product remainder of $x$ and $y$ at $n$`, `the frobenius rotation
  coefficient of $x$ and $y$ at $n$`; `$V$ is isocrystalline over $k$` (some structure of an isocrystal,
  `k` perfect of prime characteristic).
- root pairings by their families of roots: `the chain top coefficient of $i$ and $j$ along $a$` (and
  bottom; `chain top/bottom index`) for a family `a` of vectors of a module over a field: of a
  crystallographic root pairing with these roots (and the dual module as the coroot space) over a
  domain of characteristic zero with finitely many roots, `0` (`j`) otherwise.
- multigraphs: `a multigraph edge set $E$ over $V$` (`QMultigraphOver V E`, a `Graph V E`):
  `the incidence set of $x$`, `the loop set of $x$`, `the opposite end of $e$ from $x$`.
- `a zero-adjoined copy $W$ over $A$` (`W ≃ WithZero A`), `the zero-stripped value of $w$`, `the
  zero-adjoined image of $a$` (`WithZero.unzero`, the coercion); the same with `one`.
- `a euclidean affine space over $V$` (a metric space with `NormedAddTorsor V P`) and `an orthocentric
  system` of its points; `a convex space over $R$` (and `over $R$ and over $S$`) for an ordered ring
  `R` of the article, `combination-commuting over $S$` (`IsConvexCombComm R S X`), `affinely convex
  over $V$` (`IsAffineConvexSpace R V P`).

Reader changes (each acts only where a sentence was not read before):
- `Doc.nounPhrase` (the check of what a class over another type asks of that type, `argNeeds`): a
  property that the binder of the other type states (`Elab.propsOf`) counts as well as its classes
  (the ordered ring of a convex space: `IsStrictOrderedRing R` is a property).
- `Elab.typeRel`: where no meaning of the words has its classes in the structures of the types, the
  properties that their binders state are looked at too (`IsStrictOrderedRing` in the needs of
  `IsConvexCombComm`, `IsAffineConvexSpace`).
- `GlossaryMain` (ModelsCheck): what a class over another type asks of it is stated with that class's
  own arguments (`[NormedSpace ℝ β]` for the model with corners).

Not read (diagnosed, not done):
- QPFs (`QPF.IsUniform`, `LiftpPreservation`, `SuppPreservation`, `MvQPF.*`): a functor `F : Type → Type`
  is no type of the article. It needs a sort of variables of kind `Type → Type` in `Ty` (bound by `Let
  $F$ be a quotient of polynomial functor`, with the class `QPF F` at it, `F α` in `Translate.tyExpr`);
  `MvQPF` in addition a family of types `TypeVec n` indexed by `Fin n` as the argument. A class on a
  dummy type that carries the functor would make `$x\in F$` readable with no meaning.
- the language of a first-order structure as an object (`Let $L$ be a first-order language`, `an
  $L$-structure $M$`): a class whose argument is a variable and not a type (a term in `Ty`).
- a lifted property between charted spaces over two model spaces (four types `[M, N, H, H']`, read by
  `Vocab.foursAt` only for two maps or for scalars); `continuous at $x$` of a map between two types
  (said of real functions only).


# Skip audit, batch V (2026-12-08): reopened rows of algebra, orders and actions

Read now (tests/GapReopenedA1 … A3, field `types`; GapReopenedA4, field `permutations`):
- `n\cdot a`, `na`, `(-n)\cdot a` of a number and an element of a type without a product and without
  scalars of its own (an additive monoid or group): the multiple `n • a` (`Elab.arith`, the methods
  `@zsmul` of additive groups and `@nsmul` of additive monoids, tried in that order, with the domains
  `n ∈ ℤ` and `n ∈ ℕ`). Before, every such product was the finding `this number is not an element of
  $M$`, so no reading changes. Not read: `na` with a letter `n` in a ring or in a module over a ring other
  than `ℝ` (the number is no element of the ring, and the multiple by an integer is not tried there).
- `g^n` in a group with an exponent that the binders of its letters make an integer and not a natural
  number (`Let $n$ be an integer.`, `g^{-n}`, `g^{m-n}`, `g^{m+n}` of integers): the integer power, the
  method `@zpow` of groups (`Elab.intExp`: numerals, and letters bound by the `Let` of the result or by
  the running text with `n ∈ ℤ`, and for a natural number with `n ∈ ℕ` or a lower bound). A natural
  exponent, and one whose letters are bound otherwise, keeps the monoid's power, as before.
- An adjective that the article defines is read before a noun of the vocabulary that begins with its
  words, where the words after it are a noun (`Doc.kindPhrase?`): `a boolean ring` after `We say that $R$
  is boolean if …` (tests/TypeDefs) is the article's `boolean` and `ring`, so the noun `boolean ring`
  (Mathlib `BooleanRing`) is in the vocabulary now.
- `a semisimple lie algebra over $K$` is the noun of Mathlib's `LieAlgebra.IsSemisimple K L` (before: the
  noun `lie algebra` with the module adjective `semisimple`, `IsSemisimpleModule K L`, true of every Lie
  algebra over a field). `$L$ is semisimple` said of a Lie algebra after `is` is still the module adjective.
- `$\zeta$ is a primitive $n$th root of unity` (the prenominal modifier `primitive $v$th` with a number
  and the noun `root of unity`, Mathlib `IsPrimitiveRoot ζ n` and `IsOfFinOrder`), and `the set of
  primitive $n$th roots of unity in $K$` after `lies in` (Mathlib `primitiveRoots n K`).
- Nouns of types: distributively acted additive monoids and abelian groups (`DistribMulAction`,
  `MulDistribMulAction`, which give `MulAction`, so `g\cdot a` is read), left-, right- and bi-ordered
  groups, a canonically ordered additive monoid with truncated subtraction, power-associative
  nonassociative rings (with natural powers as a class of their own, `Leanify.Types.VNatPow`, and their
  `.pow` method), multiplicative normed groups, Klein four-groups, function fields over a field (a
  structure that exists: `Leanify.Types.VFunctionFieldOf`), semisimple Lie algebras, lattice-ordered
  commutative groups with their positive and negative parts (`a⁺ᵐ`, `a⁻ᵐ`, the phrases of the additive
  parts with a second meaning by the class of the type); the additive counterparts of `orbit`, `block`,
  `fixed set` and `preprimitive`; the torsor quotient `p /ₛ q` and `g\cdot p` of a torsor; the cyclic
  shift of `{1, …, n}` in the field `permutations` (`finRotate`).

Not read (diagnosed, not done):
- `Let $\zeta\in K$ be a primitive $n$th root of unity.`, `Let $\zeta$ be a primitive $n$th root of unity
  in $K$.`: the binder's noun phrase has a formula inside it, before the noun, which the forms of `Let`
  take for the variable; only the predicate `$\zeta$ is a primitive $n$th root of unity` is read.
- `Let $A$ be the set of prime factors of $a$.` (any notion that begins with `set of`): the binder reads a
  set of objects of a noun; such notions are read after `lies in`.
- `FunctionField.classNumber`: the class number needs the chosen algebra structures of `F` over `Fq[X]`
  and `RatFunc Fq` with their scalar tower (five instance arguments over types built from `Fq`); a
  function field is said as a structure that exists. It would need a class of the article that carries
  these structures as data over the built types (a `TyCon` whose Lean class bundles `Algebra Fq[X] F`,
  `Algebra (RatFunc Fq) F`, `IsScalarTower`, `FunctionField Fq F`), and a finite field noun under it.
- `Module.IsTorsion' M S` for a submonoid `S` of scalars other than the powers of one element.


# Reopened by the skip audit, batch W (2026-12-08): subsets, heights, eigenvalues, objects of fixed types

Read now (tests/GapReopenedB1 … B4, the last with `vocab={types,complex}`):
- `lindelöf` (`lindelof`), `sigma-compact`, `simply connected`, `totally separated` of a subset of a topological
  space (Mathlib `IsLindelof`, `IsSigmaCompact`, `IsSimplyConnected`, `IsTotallySeparated`), beside the adjectives
  of the space, as `totally disconnected` was; `with the upper set topology`, `with the lower set topology` (the
  Alexandrov topologies, `Topology.IsUpperSet`/`IsLowerSet`, said of an ordered topological space).
- `the column $j$ of $A$`, `the $j$th column of $A$` of a rectangular matrix (a family of maps) and of a square
  matrix: a map of the row indices, `Let $c$ be the column $j$ of $A$` binds it pointwise (`Matrix.col`).
- `the graph of $f$ on $A$`, a relation from `X` to `Y` (`Set.graphOn`); `the region between $f$ and $g$ over
  $A$`, a subset of the product `X\times\mathbb{R}` through `Pairs` (`regionBetween`).
- Numbers only: `the $n$th integer-indexed Fibonacci number` (`Int.fib`), `the first (second) integer Bézout
  coefficient of $a$ and $b$` (`Int.gcdA`, `Int.gcdB`); the words of the fields `combinatorics` and `arithmetic`
  for natural numbers keep their meanings (`Nat.fib`, `Nat.gcdA`), which are not meaningful at negative numbers.
- Heights: `a product formula field` (the data class `Height.AdmissibleAbsValues`), `the multiplicative
  (logarithmic) height of $x$` of an element or of a family indexed by a set, `the total weight of $K$`; on a number
  field `the relative multiplicative (logarithmic) height of $x$` and `the absolute multiplicative (logarithmic)
  height of $x$`. A number field is a property class, which a sentence may state of a product formula field, so the
  entries of number fields under the same words had two meanings there: they have words of their own.
- Eigenvalues: `the $k$th largest eigenvalue of $A$` of a square matrix over an rclike field (`λ_1 ≥ … ≥ λ_n`,
  `Matrix.IsHermitian.eigenvalues₀` at `k - 1`, `0` out of range or for a matrix that is not Hermitian), `the
  eigenvalue of $A$ at $i$` (`Matrix.IsHermitian.eigenvalues`); `Hermitian` of a square matrix over an rclike
  field (class 38 does not give the star ring 93 that the vocabulary's `Hermitian` needs); `symmetric` of a map of a
  real inner product space to itself (`LinearMap.IsSymmetric` of the linear map) and `the $k$th largest eigenvalue
  of $T$` (`LinearMap.IsSymmetric.eigenvalues`, finite-dimensional spaces).
- `the conformal factor of $f$ at $x$`, `the lower (diagonal) LDL factor of $A$` (index set finite and totally
  ordered; `LocallyFiniteOrderBot` from the finite order), `the diagonal matrix of $d$` (`Matrix.diagonal`),
  `analytic on $A$` (`AnalyticOn`), `the supremum (infimum) of $A$` of a subset of a complete lattice, an object
  (`sSup`, `sInf`; `a supremum of $A$` stays `IsLUB` in any ordered set).
- Objects of a fixed Lean type through a constructor at a type that the vocabulary uses at `ℝ` (as `a bounding
  sieve`): `a level-one modular form` (`Σ k, ModularForm 𝒮ℒ k`) with `the weight of the modular form $f$`, `the
  completed L-function of $f$ at $s$`, `the L-function of the modular form $f$ at $s$` (`ModularForm.Λ`, `L`, at
  `k > 0`): the special case of level one of Mathlib's forms for any arithmetic subgroup.
- A type of real test functions over a space, `Let $F$ be a real test function space over $X$.` (`FunLike F X ℝ`
  as a class over `X`, `Leanify.Types.WRealFunLikeOf`): `$T$ is vanishing on $U$` and `the distributional support
  of $T$` of a real distribution `T : F → ℝ` (`Distribution.IsVanishingOn`, `dsupport`): the special case of real
  test functions and real values of Mathlib's maps `F → V` from any `FunLike F α β`.
- A set of sets of subsets as the value of a notion, bound by `Let $\mathcal{D}$ be …`: `the dual set system of
  $\mathcal{A}$ relative to $S$` (`Finset.dualFamily`, of the finite members of `𝒜` and a finite `S`).
- Reader: `If $a\in A^c$, …` bound the letter `c` of the complement as an unused real variable. `Doc.dropBoundIndices`
  now leaves out the letter `c` of `A^c` where `A` is a set of the scope (`envBinders`, `fixed`) and every use of `c`
  in the condition is such a superscript, and the command `\complement` of `A^{\complement}`.

Not read (diagnosed, not done):
- `$T$ vanishes on $U$`: the verb `vanishes` is read by another form up to `vanishes`; the adjective is.
- `Let $D$ be the NOTION` of a square matrix (`unsupported construction`), and a notion of a matrix inside the slot
  of another (`the diagonal entry of the diagonal matrix of $d$ at $i$`): the claims use the notion in one slot.
- `For every $A\subseteq X$, if $a\in A^c$, …`: a set bound in the same sentence is not in the scope that
  `dropBoundIndices` sees; `c` still gets a binder there (the conditions of `binderInfosRaw` have `before`, the
  test of `isHyp` only names).
- `λ_{k+1} ≤ λ_k`: the eigenvalues are `0` out of range, and the number of elements of an index set (a type) is not
  read (`the number of elements of $I$` is a type mismatch), so the order of the eigenvalues is not stated.
- Mathlib's general forms of the special cases above: distributions `F → V` into a type of the article and test
  functions into another (four types: a map from a type bound over two others to a fourth, not among
  `Vocab.foursAt`'s cases), modular forms of an arithmetic subgroup and a weight that a sentence names (a type that
  depends on a subgroup and a number).


# Wave 1, batch Y (2026-12-09): bijections and embeddings said as maps

The device (DEVICE_BRIEF): an argument `e : X ≃ₗ[K] Y` (`≃+*`, `≃ₐ[K]`, `≃+`, `≃*`, `≃L[K]`, `≃ₜ`, `≃ᵐ`, `≃ᵢ`,
`≃o`, `↪`, `↪o`) is a map `f : X → Y` that the reader binds, with `∃ e, ⇑e = f` (unique by
`DFunLike.coe_injective`); a value computed from it is `if h : ∃ e, ⇑e = f then F (Classical.choose h) else
<default>` (`0` or `1` of an algebraic structure, a constant map of a nonempty domain otherwise: the class
`nonempty` of the domain is then a need of the entry); a value of a bundled type is said by its map `⇑(F …)`.
Tests: tests/GapDeviceY1 … Y2, field `types`.

Read now:
- Nouns of maps: `linear isomorphism`, `linear equivalence` (modules or vector spaces over the same `K`),
  `continuous linear equivalence`, `continuous linear isomorphism`, `additive isomorphism` (two sets with an
  addition), `multiplicative isomorphism` (with a multiplication), `measurable equivalence`, `order
  isomorphism`, `order embedding`, each `∃ e : <bundled type>, ⇑e = f`; of maps of a module to itself
  `transvection`, `dilatransvection` (Mathlib's sets `LinearEquiv.transvections`, `dilatransvections`, by the
  member device); `computable in both directions` of a map between primcodable sets (`Equiv.Computable`).
  `bijection`, `injection`, `homeomorphism`, `group isomorphism`, `ring isomorphism`, `algebra isomorphism`,
  `bijective isometry` were read and are used as they are (predicates of the map).
- `an inner product space $V$ over $K$` for an rclike field `K` (a `kindOver`; `inner product space` alone stays
  the real one), with `finite-dimensional`.
- The inverse of a bundled bijection: `the inverse linear isomorphism (linear equivalence, continuous linear
  equivalence, continuous linear isomorphism, algebra isomorphism, ring isomorphism, additive isomorphism,
  multiplicative isomorphism, group isomorphism, homeomorphism, measurable equivalence, isometry) of $f$`
  (`LinearEquiv.symm` … `IsometryEquiv.symm`).
- Named bijections said by their maps: `the frobenius automorphism of $R$ for $p$`, `the iterated frobenius
  automorphism of $R$ for $p$ and $n$` (perfect rings), `the frobenius automorphism of $L$ over $K$` (an
  algebraic extension of a finite field), `the permutation extending $\sigma$ along $f$`
  (`Equiv.Perm.extendDomain` along an injection), `the adjoint of $T$` (finite-dimensional inner product spaces
  over an rclike field), `the linear map of $A$` and `the matrix of $T$` (square matrices and linear maps of
  the tuples `I → R`: `Matrix.toLin'`, `LinearMap.toMatrix'`), `the taylor shift of $p$ by $r$`
  (`Polynomial.taylorEquiv`).

Not read (diagnosed, not done):
- Linear forms as arguments (`Module.reflection`, `LinearEquiv.transvection` of a form `f` and a vector with
  `f v = 0`): `$f\colon V\to K$` linear into the scalars is not read (`linear` needs `K` as a module over
  itself in the class table); the noun `linear form` (`∃ φ : Module.Dual K V, ⇑φ = f`) belongs to the map
  device.
- Sets of maps as objects: groups of automorphisms (`IntermediateField.fixingSubgroup`, `fixedField`,
  `galRestrict`, `AlgEquiv.restrictNormalHom`), bijections between sets of homomorphisms
  (`MulEquiv.monoidHomCongrLeft`, `….symmEquiv`), morphisms of categories as types.
- `the reindexing of $A$ along $e$` (`Matrix.reindexAlgEquiv`, a square matrix indexed by `I` and a bijection
  `e : I → J`): an entry of three types (entries, `I`, `J`) whose third type is an argument of no class of the
  others is not instanced (`unknown noun`); `Let $B$ be the NOTION` of a matrix or a polynomial is not read
  either (state the claim with the notion inside: `the matrix of $T$ equals $A$`).
- Isomorphisms of objects with a universal property over a third (`IsLocalization.algEquiv`,
  `IsFractionRing.ringEquivOfRingEquiv`, `IsAlgClosure.equivOfEquiv`): four types and the property as a class
  with ring homomorphisms as arguments.
- Most rows of the list are constructions that an article does not name and were recorded `skip` (the
  composition `….trans`, read as `g\circ f`; `….refl`; forgetful coercions `….toX`; promotions `ofBijective`;
  transports along equalities; canonical isomorphisms of products, function types and `Fin n`; formulas read
  already such as `Homeomorph.addLeft`; images of subobjects).


# Wave 1, batch Y, part 2 (2026-12-09): more kinds of bundled bijections (tests/GapDeviceY3)

Read now:
- Nouns of maps (the device's `∃ e, ⇑e = f`): `star algebra isomorphism` (star rings that are algebras over the
  same `K`: `Let $A$ be a star ring and an algebra over $K$`), `uniform isomorphism`, `lie algebra isomorphism`
  (over the same `K`), `dilation equivalence` (metric spaces), `ordered ring isomorphism`, `isomorphism of
  ordered rings`, `affine isomorphism`, `affine equivalence`, `continuous affine isomorphism`, `continuous affine
  equivalence` (the last four between modules or normed spaces as affine spaces over themselves: the special
  case of Mathlib's `AffineEquiv`, `ContinuousAffineEquiv` between torsors); `carrying $R$ to $S$` of a map
  between two sets with relations (`RelIso`), read after `is` (`If $f$ is carrying $R$ to $S$, …`).
- Their inverses: `the inverse star algebra isomorphism (uniform isomorphism, lie algebra isomorphism,
  dilation equivalence, ordered ring isomorphism, affine isomorphism, continuous affine isomorphism) of $f$`,
  `the inverse relation isomorphism of $f$ for $R$ and $S$`; `the reflection in $U$` of a subspace of an inner
  product space over an rclike field (`Submodule.reflection`, where `U` has an orthogonal projection).

Not read (diagnosed, not done):
- `a bijection carrying $R$ to $S$` in a binder: a postnominal modifier with a participle and two variables is
  not read inside the noun phrase of `Let $f\colon X\to Y$ be …`, only after `is`.
- Affine isomorphisms between affine spaces over two different modules (`P₁ ≃ᵃ[k] P₂` with `AddTorsor V₁ P₁`):
  five types in one entry.
- Dual spaces, bilinear forms and perfect pairings (`LinearMap.toPerfPair`, `Matrix.toBilin'`,
  `LinearEquiv.dualMap`), multilinear and alternating maps as objects (`continuousMultilinearCurryFin1`), algebras
  of functions (`cfcHomTransfer`), characters: they need objects of the map device first.


# Wave 1, direct rows, batch Y, part 3 (2026-12-09): limits, monoidal morphisms, measures, probability (tests/GapDeviceY4 …)

Read now (no reader change; constants over morphisms in `SegA.indexed`, which take the objects of their
morphisms as implicit arguments):
- Objects built from morphisms, as notions (`Let $P$ be the pullback of $f$ and $g$`): `pullback of $f$ and $g$`,
  `pushout of`, `kernel of`, `cokernel of`, `image of`, `equalizer of`, `coequalizer of`, `abelian image of`,
  `abelian coimage of`, `self-pullback of` (`pullback.diagonalObj`); each needs its class of the category (`a
  category with pullbacks`, `a preadditive category with kernels`, `an abelian category`, …).
- Morphisms built from morphisms or objects, as notions that a sentence uses as subjects (`the first pullback
  projection of $f$ and $g$ is a monomorphism`): pullback projections, pushout inclusions, kernel inclusion, cokernel
  projection, image inclusion and corestriction, equalizer inclusion, coequalizer projection, pullback diagonal,
  pairing and copairing, product, coproduct and biproduct morphisms, product, coproduct and biproduct projections and
  inclusions, terminal and initial morphisms, product diagonal, coproduct inclusion and product projection of a family
  at an index, left and right whiskering, tensor morphism, tensor pairing, tensor projections and discard morphism of
  a semicartesian monoidal category, groupoid inverse.
- Relations of morphisms (`$f$ has a pullback with $g$`, `with a kernel`, `with an image`, `with an equalizer with`,
  `pullback-forming beside $k$ over $f$ and $g$` = `IsPullback h k f g`, `pushout-forming beside`,
  `kernel-pair-forming beside $b$ over $f$`, `reflexively paired to`, `pullback-admitting`, `left-lifting against`),
  nouns of morphisms said of a bound morphism (`If $f$ is a split epimorphism, …`: `split epimorphism`, `split
  monomorphism`, `regular epimorphism`, `regular monomorphism`, `strong epimorphism`, `effective epimorphism`, `weak
  equivalence`, `fibration`, `cofibration`).
- Measures: adjectives (`sigma-finite`, `s-finite`, `locally finite`, `haar`, `additive haar`, `regular`, `outer
  regular`, `inner regular`, `weakly regular`, `zero-or-probability`, `uniformly locally doubling`; `finite on compact
  sets`, `invariant under left addition` and its variants, `with null singletons`,
  `inner regular on sets of finite measure`, `with positive mass on nonempty open sets`), relations (`absolutely continuous with respect to $\nu$`, `with a
  lebesgue decomposition against`, `quasi-measure-preserving for $\mu$ and $\nu$`, `distributed according to $\nu$ under $\mu$`,
  `identically distributed to $g$ under $\mu$ and $\nu$`, `independent of $g$ under $\mu$` of maps and of sets of
  subsets, `mutually independent under`, `ae-disjoint from $B$ under $\mu$`, `ergodic for`, `with a finite
  integral under`, `locally integrable (on $A$) under`), notions (`pushforward of $\mu$ under $f$`, `pullback measure of`,
  `real measure of $A$ under $\mu$`, `tilted measure of`, `counting measure on`, `singular part of $\mu$ with respect
  to $\nu$`, `conditional measure of $\mu$ on $A$`, `measurable hull of`, `convolution of`, `multiplicative
  convolution of`, `hausdorff measure of dimension $d$ on`, `average of`,
  `covariance of $f$ and $g$ under $\mu$`, `moment generating function of`, `cumulant generating function of`,
  `log-likelihood ratio of`).
- New kinds: `Borel topological group`, `Borel topological additive group`, `Borel topological abelian group`, `Borel
  metric space` (a topological structure with the measurable structure of its Borel sets: two structures that one
  binder cannot combine with `and`).

Not read (diagnosed):
- A morphism-valued notion cannot be bound by `Let $p$ be the …` (unsupported construction: the binder would be of the
  sort of morphisms without its guards); the claims use such notions as subjects. The claims with measure-valued
  notions also use them as subjects (`Then the tilted measure of $\mu$ by $f$ is absolutely continuous with respect
  to $\mu$`).
- A noun of morphisms of two words is not read in a binder with a signature (`let $f\colon X\to Y$ be a split
  epimorphism`: read as `split` and `morphism withsource withtarget`); it is read after `is`. In a binder of a model
  category, `let $f\colon X\to Y$ be an isomorphism` is ambiguous (several nouns `isomorphism`).
- `has` before a `with` phrase is read for `with null singletons`, `with a kernel`, `with a finite integral under $v$`,
  not for `with law $v$ under $v$` or `with finite integral under $v$`; a modifier that begins with a word of another
  reading is not read past it (`positive on …`, `open-positive`).
- A notion that begins with a variable is not read as a subject (`the $d$-dimensional hausdorff measure on $X$ is …`).
- A family of measures indexed by the points of a space as an argument (`Measure.bind`); the support of a measure
  (its module `Mathlib.MeasureTheory.Measure.Support` has no `.olean.private` here).
- Two `with` classes in one binder of a category (`a category with images and equalizers`) and two kinds joined by
  `and` (`a topological group and a Borel space`) are not read; the second class can be a hypothesis (`suppose that $C$
  has equalizers`).
- The chosen structure morphisms of an object (`MonObj.mul`, `ComonObj.comul`, …), data chosen on a morphism
  (`ChosenPullbacksAlong`), morphisms defined under a proof (`pullback.lift`, `kernel.lift`, `pullback.map`),
  dependent families of morphisms (`Sigma.desc`, wide pullbacks), bicategories, actions of monoidal categories,
  concrete categories, a preordered set as a category, two measurable structures on one type (`Measure.trim`),
  products of measurable spaces as spaces of measures (`Measure.pi`, `Measure.fst`), sets of measures.


# Wave 1, direct rows, batch Y, part 4 (2026-12-09): abelian images, weak limits, chosen morphisms, ergodic notions (tests/GapDeviceY11, GapDeviceY13, GapDeviceY14)

Read now (no reader change; the batch's modifiers and notions are in lists of their own, `modsY4`, `notionsY4`):
- Notions over morphisms: `coimage-image comparison of`, `abelian image inclusion of`, `abelian coimage projection
  of`, `abelian image corestriction of`, `abelian coimage factor of`, `weak pullback of $f$ and $g$` and its two
  projections, `weak equalizer of` and its inclusion, `weak kernel of` and its inclusion, `pushout codiagonal of`,
  `image precomposition comparison of $f$ and $g$`; over objects: `coproduct codiagonal of`, `first coproduct
  projection of`, `injective inclusion of`, `truth morphism of $C$`.
- Measures: `finitely strongly measurable under`, `null-measurable under`, `pre-ergodic for`,
  `quasi-ergodic for`, `independent of $B$ under $\mu$` of sets, `mutually independent under` of families of sets,
  `everywhere positive under`, `hahn-decomposing $\mu$ against $\nu$`; adjectives `complete`,
  `dichotomous` (`IsZeroOneMeasure`); notions `essential infimum of`, `inversion image of`, `negation image of`,
  `everywhere-positive part of $A$ under $\mu$`, `levy-prokhorov distance of`, `central moment of $f$ of order $p$
  under`, `spanning set of $\mu$ at $n$`, `sigma-finite set of`, `chosen additive haar measure on`.

Drafted, not yet certified (left for a later batch): over families of objects `coproduct projection of $X$ at $i$`,
`product inclusion of $X$ at $i$`, `biproduct projection of`, `biproduct inclusion of`; relations of morphisms
`jointly monomorphic alongside`, `coreflexively paired to`, `with a weak pullback with`, `with a weak equalizer with`,
`with a weak kernel`, `pushout-admitting`, `with a split coequalizer with`, `with a split equalizer with`,
`equivalence-relation-forming beside`, `deterministic`; nouns `strong monomorphism`, `extremal epimorphism`, `normal
epimorphism`, `normal monomorphism`.

Not read (diagnosed): families of parallel morphisms (`wideEqualizer`), dependent families of morphisms (`biproduct.lift`,
`Sigma.map`, wide pushouts), morphisms under a proof or an instance hypothesis (`imageToKernel`, `retraction`, `χ`),
the internal hom (a functor), quivers, subobjects as a type, complexes and simplicial objects, chosen witnesses of a
property (`IsRegularEpi.W`, `IsFiltered.coeq`: skip). An adjective whose phrase ends in `with $v$` is not read
(tested: `$f$ is jointly monomorphic with $g$`, `… together with $g$`), nor `$f$ forms a jointly monomorphic pair
with $g$` (read as a noun): the draft phrase of `JointlyMono₂` is `jointly monomorphic alongside $g$`.
Left open because their modules have no `.olean.private` here (a build of TypesModel that imports them would
compile them): `BicartesianSq`, `Conservative`, `MeasureDense`,
`IsSeparable` of a measure, `Measure.toFinite`.


# Wave 1, batch Z (2026-12-09): substructures, elements of a subset and filters, said through a device

Read now (tests/GapDeviceZ1 … Z11; no reader change):
- Substructures are subsets with a property, as subgroups and ideals were: `∃ K : AddSubgroup G, (K : Set G) = s`.
  New nouns of subsets: `additive subgroup`, `submonoid`, `additive submonoid`, `cartan subalgebra`, `left ore set`,
  `left additive ore set`, `full lattice` (a `Submodule ℤ E` with the discrete topology that is a `ℤ`-lattice of a real
  normed space). A predicate of a substructure is `∃ K, (K : Set G) = s ∧ P K` (the structure is unique,
  `SetLike.coe_injective`); a value is taken of `Leanify.Types.ZSubOf s d`, the structure whose set is `s` and `d`
  (the structure that `s` generates) where there is none (`ZSubOf_coe`); a result is said by its set. The same
  adjective for different structures of one type would be two meanings for a ring (a monoid and an additive
  monoid): such adjectives say which structure (`finitely generated as an ideal`, `… as a submodule`, `… as a
  submonoid`, `… as an additive submonoid`, `… as a subgroup`, `… as a subalgebra`, `multiplicatively saturated`).
- Filters are sets of subsets (`Set (Set X)`, the type `(SP ⟶ .prop)`): `Let $\mathcal{F}$ be a filter on $X$` and
  `an ultrafilter on $X$` (nouns with `on`, as `simple graph`), `proper` (`Filter.NeBot`), `countably generated`,
  `Cauchy`, `totally bounded`, `measurably generated`, `stable under countable intersections`. A predicate with a
  filter is `∃ F : Filter X, F.sets = 𝒜 ∧ P F` (unique, `Filter.filter_eq`); a value is taken of
  `Leanify.Types.ZFilOf 𝒜`, `⊥` (the filter of all subsets) where `𝒜` is no filter (`ZFilOf_sets`); a filter that a
  construction gives is said by its set of members (`the image filter of $\mathcal{F}$ under $f$`, `the
  neighbourhood filter of $A$`, `the cofinite filter on $X$`), and `$A$ lies in …` is membership. The members of
  the uniformity are relations (`Let $V$ be an entourage on $X$`, `$V(x,x)$`). Real functions and maps into an
  ordered set along a filter: `eventually equal to $g$ along $\mathcal{F}$`, `eventually at most`, `eventually
  bounded above along`, `maximized at $a$ along`; families of maps: `uniformly convergent to $g$ along
  $\mathcal{F}$ (on $A$)`, `locally uniformly …`, `uniformly cauchy along …`; a family of subsets as a basis:
  `$\mathcal{F}$ is based on $s$ over $J$` (the family `(s_i)_{i\in I}` is at `[I, X]`: an entry about a family and a
  filter must have the indices first, `P = I`, or it is never instantiated).
- A map on a subset is a map on the type whose values off the subset are those of the map it restricts (`the
  restriction of $f$ to $A$`, `Set.domRestrict`; `the restriction of $\preceq$ to $A$`, `Subrel`); a graph on a subset
  is the graph on the type without edges at the other vertices (`the induced subgraph of $G$ on $A$`,
  `(G.induce A).spanningCoe`); the other rows of `via:member` whose map on the type is the map itself or the identity
  are skipped.
- A subset of a ring with a type after the words: a modifier of `SQ` whose argument is a type of the article, named
  as the set of its elements, is read (`let $M$ be a submonoid of $R$ with localization $S$`, Mathlib `IsLocalization
  M S`; `$I$ is adically complete on $M$`, `with prime localization $S$`). A modifier of a noun of types with a set
  argument (`$S$ is a localization of $R$ at $M$`) is not read: `Doc.kindPhrase?` takes the object after the words for
  a type (`"a localization at" is said of two types`).

The vocabulary of the segment grew past what the code generator compiles as one list literal (`maximum recursion
depth reached in the code generator` at a table of ~150 constants and at the segment's notions): the library of the
batch generators (`lib.py`) now puts constants beyond 100 per table into new tables `tableN` joined in `def table`,
and the entries of a batch into lists of their own (`def notionsZ1 : List Notion := [ … ]`, at most 80 each) joined at
the end of the segment's list (`… ] ++ notionsZ1`). Another generator that inserts many entries at the start of the
segment's lists can hit the same limit.

Not read (diagnosed, not done):
- a phrase that begins with `non-` (`non-unital subring generated by`, `submonoid of non-zero-divisors`): written
  `nonunital`, `nonzerodivisors`; a notion that begins with an adjective of the vocabulary (`self-adjoint part of`)
  is not read; `a natural number` has two meanings in the core (with and without `0`): the claims say `an integer
  $n\ge0$`; `$H$ is commensurable with $H$` is not read (`with $v$` after an adjective): `commensurable to`.
- `uniformly convergent` of real families had two meanings (an entry for `ℝ` beside the one for uniform spaces,
  which the real numbers are): only the uniform one is kept.
- products of a family of types (`Filter.pi`, `Submodule.pi`, …), maps of subsets as arguments (`Filter.lift`,
  `Filter.lift'`), families of filters (`Filter.bind`).
- a modifier that begins with an article (`$s$ is an almost-everywhere cover along …`) is not read after `is`: said
  as an adjective (`almost-everywhere covering along $\mathcal{F}$ for $\mu$`).
- `star ring` (class 93) gives `StarMul` but not `StarAddMonoid` (class 229), though Mathlib's `StarRing` is one: an
  entry that needs `[StarAddMonoid R]` is never instantiated for a star ring (`selfAdjoint`, `skewAdjoint` are entered
  with `[Ring R] [StarRing R]`). Adding 229 to the `gives` of class 93 would let such entries read for star rings.
- The reading of a lemma can depend on the lemmas before it in the article (a reader issue, not diagnosed further):
  `Let $I$ be a set, let $X$ be a topological space, let $(f_i)_{i\in I}$ be a family of maps from $X$ to
  $\mathbb{R}$, …, let $A\subseteq X$. If $f$ is locally uniformly convergent to $g$ along $\mathcal{F}$ on $A$, …` is
  read alone, and after any one other lemma, but only partly after a lemma with `Let $X$ be a topological space`
  followed (at any distance) by a lemma with `Let $X$ be a set` (with a uniform space `Y` for the values it is read).
  A test article made from claims that were each read alone can therefore have a lemma that is not read; the
  generator's articles were checked as articles (`leanify check`, lemmas = claims = proofs).

Proofs of claims (for later batches): the core binds `an ideal of $R$`, `a prime ideal of $R$`, `a subgroup of $G$`
bundled (`(I : Ideal R)`, `(P : Ideal R) [P.IsPrime]`), so a predicate of it is proved as `⟨_, rfl, …⟩`; the Lean
statement shows the wrappers of the model unfolded (a `simp only [ZFooOf, …]` fails the unused-argument linter); a
conclusion `… and …` makes two claims of one lemma (the article then has more claims than proofs); `$0$ (or $1$)
lies in the …` is proved by `apply ZZeroMem` (`ZOneMem`) or `apply zero_mem` (`one_mem`): `exact ZZeroMem _` leaves
the instance problem `ZeroMemClass ?S ?α` stuck.


# Category theory as a reader capability, batch U (2026-12-09): functors, the opposite category, natural transformations

Read now (tests/GapCatU1 …):
- A functor between two categories of the article is an object of a sort that a constructor of the
  vocabulary builds from the two (`functor`, `Leanify.Types.UFunctorOf C D := C ⥤ D`, used as
  `.tapp (.tapp (.tcon UF) C) D`, as `Matrix I I R` is built from two types; no change of `Ty`).
  `Let $F\colon C\to D$ be a functor.`: `Doc.headOf` binds the variable of a signature at a sort that
  one constructor builds from the two types of the signature (`Doc.builtOnSig`), where the noun has
  such a sort (before: the noun's type had to be `C → D`, an `E.type`). The entries of two types about
  functors are read at `(C, D)` by `Elab.ensureMaps`, as for a map.
- `F(X)` and `F(f)`: two methods `.call` of the sort; `Elab.term` takes, of several `.call` methods
  of a type, the one of the argument's type (`Elab.methodsOf`; also of a head that a formula gives,
  `F^{\mathrm{op}}(X)`, `Elab.applyArgs`). `G\circ F`: a method `\circ` written for three types,
  read at `(C, D, E)` where the composite is formed (`Elab.ensureBuiltTriple`, also for functors of
  a category to itself, which the rules of `ensureMaps` exclude; `Elab.builtComposition`).
- The words about a functor that a formula gives (`$G\circ F$ is faithful`, `the identity functor of
  $C$ is full`) are read at its two categories (`Elab.ensureBuiltSort`, from `Doc.vocabPredicate`).
- Natural transformations (checkpoint 2): the functors from `C` to `D` make a category (a constant of the
  role `built class` whose type is `SmallCategory (UFunctorOf C D)` and whose meaning is the instance
  `USmallFunctor`, Mathlib's `Functor.category`); `Elab.ensureBuiltSort` reads the entries of one type at
  the sort with that class, so its morphisms are the natural transformations: `$\alpha\colon F\to G$`
  (`Doc.nounPhrase`, `sigAt`: the source and the target may be objects of such a sort; the letter of a
  signature may be Greek, `$\varphi\colon X\to Y$` of any morphism, which was read of Latin letters
  alone; `a natural isomorphism $\alpha\colon F\to G$` keeps its noun), `$\beta\circ\alpha$`,
  `$\mathrm{id}_F$`, `$\alpha$ is an isomorphism`. `\alpha_X` (`Elab.subTm`) and `\alpha(X)` are the
  component (`α.app X`); of a composite, `(\beta\circ\alpha)(X)` (`Elab.componentAt`: where `(f\circ g)(x)`
  as `f(g(x))` is not read, in an article with a sort of functors).
- Relations of two functors and of two categories: `$F$ is naturally isomorphic to $G$`
  (`Nonempty (F ≅ G)`), `$F$ is left adjoint to $G$`, `$G$ is right adjoint to $F$` (`Nonempty (F ⊣ G)`),
  `$C$ is equivalent as a category to $D$` (`Nonempty (C ≌ D)`).
- Isomorphisms (`X ≅ Y`) are said by a morphism that is one (the ledger's device
  `via:isomorphism(CategoryTheory.Iso)`), canonical ones by their morphism (`(α_ X Y Z).hom`).
- `$C^{\mathrm{op}}$` binds a type of the article (`Doc.newOpposite`, as `X\times Y` binds a product):
  a category with the class `UOppositeOf C` and the statement of the role `opposite`, which the
  translator states as Mathlib's `Cᵒᵖ` (`Translate.builtOpposite`, theorem `uop_built`).
  `X^{\mathrm{op}}`, `f^{\mathrm{op}}` (`Elab.oppositeTerm`, by the roles `op`, `unop`, `hom op`,
  `hom unop` of the list `SegA.roles`): `Opposite.op X`, of an object of `Cᵒᵖ` `Opposite.unop X`,
  `f.op`, `f.unop`, in Mathlib's names where the type is `Cᵒᵖ`; functors from `C^{\mathrm{op}}`;
  `F^{\mathrm{op}}` (role `functor op`, `F.op`) as a functor (`$F^{\mathrm{op}}$ is faithful`).
- Fixed on the way: `Let $f\colon X\to Y$ be an isomorphism.` (`monomorphism`, `epimorphism`) in an
  article with two categories had two meanings (the nouns of both categories); it takes the noun of the
  morphism's own sort now.

Not read (diagnosed, not done):
- `F^{\mathrm{op}}(X^{\mathrm{op}})`, the value of the opposite of a functor (role `functor op`): "an
  element of the opposite where a structure is expected"; the functor `F^{\mathrm{op}}` itself is read.
- `(\beta\circ\alpha)_X`, a subscript on a formula, is not read: `(\beta\circ\alpha)(X)` is; `(\mathrm{id}_F)(X)`
  is not ("id is not defined"): the identity is said by a binder, `If $\eta=\mathrm{id}_F$, then …`.
- functors into a category of functors (`Functor.const`, `curry`, `flip`, `whiskeringLeft`,
  `evaluation`, `yoneda`): the sort `C ⥤ D` is no type of the article, so a functor into it has no
  sort; it would be a type of the article bound like `C^{\mathrm{op}}` (a built type with a class
  `UFunctorCategoryOf C D` and the translator writing `C ⥤ D`).
- `Let $I$ be the identity functor of $C$.`: a notion whose value is of a built sort is not read
  after `Let`; say a property of it.
- large categories (`Type`, `ModuleCat R`, `TopCat`): `Model.base : Nat → Type` and `Ty.kind` are
  universe 0; a category in `Type 1` needs `Ty.kind` with a universe and `Translate.tyExpr` at
  `Type 1` (the design note of REPORT U).


Read now, checkpoint 3 (tests/GapCatU5 … U6):
- Classes of morphisms and of objects, limits and forks: a class of
  morphisms of `C` is a set of its morphisms with their ends, `Set (ArrowsOf C)` with `ArrowsOf C = Σ X Y, X ⟶ Y`
  (the noun `class of morphisms of $C$`); `$f\in W$` of a morphism `f : X ⟶ Y`, which the translator binds at
  `X ⟶ Y`, is `⟨X, Y, f⟩ ∈ W` (`Translate.withEnds`). Mathlib's `MorphismProperty C` is said through the set
  (`UMorphismPropertyOf W := fun X Y f => ⟨X, Y, f⟩ ∈ W`, and back `USetOfMorphisms`): the modifiers
  `multiplicative`, `containing the identities`, `stable under composition` (`base change`, `cobase change`,
  `retracts`), `with the two-out-of-three property`, `with a left (right) calculus of fractions`, `respecting
  isomorphisms`, `inverted by $F$`, of a functor `localizing at $W$`; the notions `the class of monomorphisms
  (epimorphisms, isomorphisms) of $C$`, `the isomorphism closure of $W$`. A class of objects is a subset of the
  category, `ObjectProperty C` as `fun X => X ∈ A`: `isomorphism-closed`, `the isomorphism closure of $A$`,
  `the essential image of $F$`, `separating (coseparating) as a class of objects`. A limit of a functor
  `F\colon J\to C` is said by its point, the noun `limit of $F$` (`∃ c : Cone F, c.pt = L ∧ Nonempty (IsLimit
  c)`; `colimit` with `Cocone`); an equalizer, a coequalizer, a kernel and a cokernel by their morphism (`$e$
  is an equalizer of $f$ and $g$`: `∃ w, Nonempty (IsLimit (Fork.ofι e w))`). The ledger's devices `class of
  morphisms`, `class of objects`, `limit`, `fork` (scripts/mathlib_gap.py) open the rows that need these types.
  Also the notions `the right (left) lifting class of $W$` (`rlp`, `llp`) and `the preimage class of $W$ under
  $F$` (`inverseImage`). The chosen limit and colimit of a functor and their projections (`limit F`, `limit.π`)
  are batch Z's rows (wave2_ct.tsv): no entries here.

Read now, checkpoint 4 (tests/GapCatU7):
- Short complexes of a category with zero morphisms, said by their two morphisms: `$f$ is exact before $g$`
  (`∃ w : f ≫ g = 0, (ShortComplex.mk f g w).Exact`) and `$f$ is short exact before $g$` (`ShortExact`), as a
  kernel is said by its fork. The ledger's devices `short complex` (`ShortComplex`) and `arrow` (`Arrow`, `Over`,
  `Under`: an arrow by its morphism with its ends, an object over or under `X` by its morphism into or out of
  `X`) open the rows that need these types.

Not read: `$g^{\mathrm{op}}$ is exact before $f^{\mathrm{op}}$`: the opposite of a category with zero morphisms is bound
without that structure (`Doc.newOpposite` gives it the classes of a category alone; Mathlib has
`hasZeroMorphismsOpposite`), so the words about zero morphisms are not read of it.

Read now, checkpoint 5 (tests/GapCatU8):
- Cochain complexes of a category with zero morphisms: `Let $K$ be a cochain complex in $C$.` binds `K :
  CochainComplex C ℤ` (`UCochainComplexOf C`, a class of one type as `List X`, with the noun `cochain complex in
  $C$`); `the object of $K$ in degree $n$` is `K.X n`, `the differential of $K$ in degree $n$` is `K.d n (n+1)`,
  `$K$ is exact in degree $n$` is `K.ExactAt n`, `acyclic` is `HomologicalComplex.Acyclic`. The index is a number of
  the article, an integer where a sentence says so (`Let $n\in\mathbb{Z}$`, `isInt n`), and the meaning takes its
  floor, `K.X ⌊n⌋` (`noncomputable`), as `Polynomial.coeff` is read at `⌊n⌋₊`: no change of the translator. The
  differentials in degrees `n` and `n+1` compose in Lean (`K.X ⌊n+1⌋` is the end of the one and the start of the
  other).

Read now, checkpoint 6 (tests/GapCatU9):
- Limits and colimits as objects, in a category with limits (colimits): `the limit of $F$` (`limit F`), `the limit
  projection of $F$ at $j$` (`limit.π F j`), `the colimit of $F$` (`colimit F`), `the colimit inclusion of $F$ at $j$`
  (`colimit.ι F j`); the rows that batch Z left for batch U. Vocabulary only (no reader or translator change). The
  comparison morphisms (`prodComparison`, `pullbackComparison`, `colimMap`, `HasColimit.isoOfNatIso`) are not done.

Not done (step 7, rest):
- `the differential of $K$ in degree $n$ is exact before the differential of $K$ in degree $n+1$`: a notion's value in
  words is no argument `$v$` of a modifier (the sentence is not read); its Lean side holds, the exactness of `K` in
  degree `n+1` (`HomologicalComplex.exactAt_iff'`).
- chain complexes (`ChainComplex C ℕ`): their differential in degree `n` goes to degree `n-1`, and `K.X ⌊n+1-1⌋₊` is
  not `K.X ⌊n⌋₊` by definition, so the differentials in two degrees do not compose as said; a differential into
  degree `n`, `K.d (n+1) n`, would.
- the morphisms of complexes (chain maps): the category of complexes is a class of the sort, which `Elab.ensureBuiltSort`
  reads only of sorts built from two types (the functors); for a sort of one type, `ensureBuiltSort` and the role
  `built class` would take `.tapp (.tcon k) a`.


# Wave 1, batch Z, checkpoint 2 (2026-12-09): the rest of the substructure, member and filter rows with 10 or more uses

Read now (tests/GapDeviceZ12, Z13; no reader change; generator incremental on checkpoint 1):
- `the localized fraction of $x$ by $y$ in $S$ at $M$` (`IsLocalization.mk'`, a notion of four arguments whose value
  lies in a type that only a type argument names, `in $S$`, the set of the elements of a localization `S`), `$M$ and
  $N$ are linearly disjoint from … over $R$` (`Submodule.LinearDisjoint`, also of subalgebras and intermediate fields
  by their sets), `minimal prime over $I$`, `fractional with respect to $S$` (`IsFractional`), `the conductor of $x$
  over $R$`, `the ramification index (inertia degree) of $p$ in $B$` (`Ideal.ramificationIdxIn`, `inertiaDegIn`),
  `the content ideal of $f$`, `distinguished at $P$`, `the $p$-nilradical of $R$`, `the maximal real subfield of
  $K$`, `the relative perfect closure of $K$ in $L$`, `subnormal` (of subgroups and additive subgroups), `the focal
  subgroup of $H$` (`Subgroup.focalSubgroupOf` is it seen in the group), `multiplicatively (additively)
  saturated`, `additively localizing at $S$`, `doubly (row, column) stochastic` of square matrices over an ordered
  semiring, `the sigmoid of $x$` (a member of the unit interval, as a real number).
- Two filters: `uniformly convergent to $g$ along $\mathcal{F}$ on the filter $\mathcal{G}$`
  (`TendstoUniformlyOnFilter`), `uniformly cauchy along $\mathcal{F}$ on the filter $\mathcal{G}$`; a real function
  `superpolynomially decaying relative to $k$ along $\mathcal{F}$`.
- `$0$ lies in the $p$-nilradical of $R$` is not read (`lies in` does not take a phrase that begins with a
  variable); `Let $I$ be the $p$-nilradical of $R$. Then $0\in I$.` is.

The library of the batch generators (`lib.py`): a second batch appended the names of its chunks of modifiers to the
last chunk of notions of the first batch (the chunks of a list stand before the marker of that list, so between the
end of the list before it and its marker): the end of a segment's list is now found before the first `def` after it.

Not read (diagnosed, not done), besides the general cases of the first section:
- Lie modules over a Lie algebra over a ring (`LieModule R L M`, three types; the vocabulary binds Lie ring modules
  over a Lie ring): weight spaces, the lower and upper central series of a Lie module, `maxTrivSubmodule`, root spaces.
- Asymptotics of topological vector spaces (`IsLittleOTVS`, `IsBigOTVS`, `IsThetaTVS`: four types; for normed spaces
  `IsLittleO`, `IsBigO`); filters on a product type (`Filter.coprod`, `Filter.curry`, `HasDerivAtFilter` on pairs);
  families of types (cylinders, projective families of measures, `Function.updateFinset`).
- `eventually empty or universal along $v$` (`Filter.EventuallyEmptyOrUniv`): `or` between adjectives is split.
- A star algebra over a commutative star ring (`StarAlgebra.adjoin`, `elemental`, `Subalgebra.starClosure`) and a
  non-unital algebra (`NonUnitalAlgebra.adjoin`) are not nouns of the vocabulary; `subfield of` is a noun of the field
  `structures` only (`Subfield.relfinrank`, `IntermediateField.relfinrank` would give it a second meaning).
- Towers of three fields (`IntermediateField.normalClosure`, `IntermediateField.LinearDisjoint` with a field as a
  type), actions on fields (`FixedPoints.subfield`), the fraction fields of two rings (`differentIdeal`,
  `Submodule.traceDual`, `Ideal.spanNorm`), a grading as an argument (`Ideal.IsHomogeneous`), parameters in the unit
  interval of measures of fixed types (`ProbabilityTheory.binomial`, `bernoulliMeasure`).


# Wave 1, batch Z, checkpoint 3 (2026-12-09): elements of `ℝ≥0`, `ℕ+`, units, `GL`, `SL` and the circle

Read now (tests/GapDeviceZ14; no reader change; generator incremental on checkpoint 2): a nonnegative real argument
is a real number (at a negative one the value at `0`, `Real.toNNReal`), a value in `ℝ≥0` is said as a real number,
the units of a monoid by their values in it:
- `the set of $k$th roots of unity in $M$` (`rootsOfUnity k M`, a subgroup of the units, as the set of their values),
  `antilipschitz with constant $K$`, `hölder continuous with exponent $r$` (`MemHolder`), `hölder continuous with
  constant $C$ and exponent $r$ on $A$` (`HolderOnWith`), `the hölder constant of $f$ with exponent $r$`
  (`nnHolderNorm`), `subgaussian with parameter $c$ for $\mu$` (`ProbabilityTheory.HasSubgaussianMGF`), `the
  arithmetic-geometric mean of $x$ and $y$` (`NNReal.agm`).
- Through the device most other rows of the wave are the device itself (`IsUnit.unit`, `Units.mk0`, `NNReal.mk`,
  `PNat.val`, `Subgroup.ofUnits`, …) or duplicates of what the reader says of the larger type (`nnnorm`, `nndist`,
  `PNat.gcd`, `PNat.Prime`, `NNReal.HolderTriple`, `Int.negOnePow`, …).

Not read (diagnosed, not done):
- Subgroups of `GL(n, R)` and `SL(n, R)` as sets of matrices, and matrices of a fixed size over a fixed ring
  (`GL(2, ℝ)`, `SL(2, ℤ)`): the congruence subgroups, arithmetic subgroups, modular form classes, the upper half plane.
- `the group of units of $S$` of a submonoid (`Submonoid.units`): the same words with the same argument types as the
  group of units of the type.
- Nouns of subsets with two arguments (`an $\varepsilon$-cover of $A$`, `Metric.IsCover`); stochastic processes
  indexed by `ℝ≥0`; measures of fixed types with a parameter (Poisson, Cauchy); classes of a measure as instance
  arguments (Haar measures, doubling measures); a sign `±1` as an argument (`Matrix.detp`, `adjp`); the continuous
  functional calculus of C*-algebras; normed rings with summable geometric series.


# Wave 3, batch T (2026-12-09): the class device (quotients, `ZMod`, functions up to a.e. equality)

`scripts/mathlib_gap.py` has the kind `class` in `DEVICES` (`HasQuotient.Quotient Quotient ZMod MeasureTheory.AEEqFun`):
a row whose only missing types are these is `open` with `needs` `via:class(…)`. Read now (tests/GapNewDevT1 …):
- An element of a quotient is said by a representative, and a result in the quotient by its class as the SET of its
  representatives, `{y | mk y = mk x}`: `the left coset of $x$ modulo $H$` (`QuotientGroup.mk`), `the additive coset of
  $x$ modulo $H$` (`QuotientAddGroup.mk`), `the residue class of $x$ modulo $I$` (`Ideal.Quotient.mk`, commutative
  rings), `the class of $x$ modulo $N$` (`Submodule.Quotient.mk`, a submodule), `the equivalence class of $x$ under
  $\sim$` (`Quotient.mk''`); `$y$ lies in …` is the equation of classes `mk y = mk x`. The subgroup, ideal or submodule
  is the subset with `∃ K : Subgroup G, ↑K = s` (`K` is unique); the class is empty where the subset is none (the doc
  strings say so). `the chosen representative of $x$ under $\sim$` is `Quotient.out`.
- A map between quotients is said by the class of the image: `the induced residue class of $x$ along $f$ modulo $I$
  and $J$` (`Ideal.quotientMap`), `the induced coset` (`QuotientGroup.map`), `the induced additive coset`
  (`QuotientAddGroup.map`), `the induced class` (`Submodule.mapQ`), `the induced equivalence class of $x$ along $f$
  under $\sim$ and $\simeq$` (`Quotient.map'`), `the residue class of $x$ modulo $I$ reduced modulo $J$`
  (`Ideal.Quotient.factor`, `Submodule.factor`); `the transversal representative of $x$ in $S$ modulo $H$`
  (`Subgroup.IsComplement.leftQuotientEquiv`, and the additive one).
- `ZMod n`: the integers modulo `⌊n⌋₊` with integer representatives `⌊x⌋`: `the residue of $x$ modulo $n$ in $R$`
  (`ZMod.cast`), `the least absolute residue of $x$ modulo $n$` (`ZMod.valMinAbs`), the characters `χ₄`, `χ₈`, `χ₈'` at an
  integer; a result in `ZMod n` by its representative in `0, …, n-1` (`ZMod.val`): `the Lucas-Lehmer residue of $p$`.
- Maps up to almost everywhere equality (`AEEqFun`): `$f$ is ae-equivalent to $g$ under $\mu$` (the equation of classes
  `AEEqFun.mk f hf = AEEqFun.mk g hg`), `the ae-class representative of $f$ under $\mu$ at $x$` (`AEEqFun.cast`),
  `ae-constant with value $c$ under $\mu$` (`AEEqFun.const`), `ae-class integrable under $\mu$` (`AEEqFun.Integrable`).

Skipped (`skip:` in the ledger, with the reason): the bundled versions of the class maps (`QuotientGroup.mk'`,
`Submodule.mkQ`, `Ideal.Quotient.mkₐ`, `ZMod.castHom`, …); the maps out of a quotient induced by a map constant on the
classes (`QuotientGroup.lift`, `Ideal.Quotient.lift`, `Submodule.liftQ`, `Quotient.liftOn'`, the `kerLift`s, and the
first isomorphism theorems `quotientKerEquivRange`, …): on representatives they are the map itself; the isomorphisms
of quotients that are the identity on representatives (`quotEquivOfEq`, `quotientBot`, `quotientQuotientEquivQuotient`,
`DoubleQuot.*`, …) or send the class of `x` to the tuple of its classes (Chinese remainder: `ZMod.chineseRemainder`,
`Ideal.quotientInfRingEquivPiQuotient`, …); the operations on classes up to a.e. equality (`AEEqFun.comp`, `pair`,
`posPart`, the `Lp` versions): the class of the composite; the auxiliary constructions of the Bochner integral
(`setToL1`, `L1.integral`) and of the conditional expectation (`condExpL1`, `condExpL2`, `condExpInd`, …); eliminators
and choices of representatives (`Quotient.hrecOn'`, `Quotient.finChoice`).

Not read (diagnosed, not done): a measure on a quotient by a group action (`QuotientMeasureEqMeasurePreimage`): a
measure of the quotient type is no element of it, which a representative does not give.


# Wave 2, batch Z, checkpoint 4 (2026-12-09): category theory rows said through the functors of batch U

Read now (tests/GapDeviceZ15 …; no reader change; generator incremental on checkpoint 3 and batch U checkpoint 1):
the rows of /tmp/probe/wave2_ct.tsv by uses that are properties of a functor `F : C ⥤ D` of batch U's sort
(`Leanify.Types.UFunctorOf C D`), with the classes of the two categories that batch U binds:
- Structures of a functor, said as "some such structure exists" (`Nonempty`): `monoidal`, `lax monoidal`, `oplax
  monoidal` (`Functor.Monoidal`, `LaxMonoidal`, `OplaxMonoidal`), `braided`, `lax braided`, `reflective`,
  `coreflective`, `monadic` (`MonadicRightAdjoint`), `comonadic` (`ComonadicLeftAdjoint`), `creating limits`,
  `creating colimits` (`CreatesLimitsOfSize`, `CreatesColimitsOfSize` at the universe of the categories), `creating
  finite limits`, `creating finite colimits`, `creating finite products`.
- Properties: `dense` (`Functor.IsDense`), `representably flat`, `representably coflat`, `preserving effective
  epimorphisms`, `preserving homology` (with `PreservesZeroMorphisms`), `reflecting finite colimits`, `with a weak
  limit` (of a diagram), `eventually constant to $j$`, `eventually constant from $j$` (an object of the source).
- With a third category, read at the categories of two functors that share one (`Elab.ensureMaps`: `[J, C, D]` for a
  diagram `K : J ⥤ C` and `F : C ⥤ D`, `[C, H, D]` for `F : C ⥤ H` and `L : C ⥤ D`): `preserving the limit of $K$`,
  `preserving the colimit of $K$`, `reflecting the limit of $K$`, `reflecting the colimit of $K$`, `creating the limit
  of $K$`, `creating the colimit of $K$`; `with a left kan extension along $L$` (right, pointwise).
- With a type that both categories are over (named as the whole set of its elements; read at `[C, D, A]` from the
  `common` scalars of `Elab.ensureMaps`): `commuting with the shifts by $A$` (`Functor.CommShift F A`, some such
  structure), `linear over $R$` (`Functor.Linear R F`, with `F` additive; `Let $R$ be a semiring`: the kind `linear
  category over $R$` needs `R` bound as a semiring, `a ring` is refused).
- A relation of three types is read in a statement about the functor (`If $F$ is preserving the limit of $K$, …`), not
  in its binder (`let $F\colon C\to D$ be a functor commuting with the shifts by $A$` is not read: the triple is read
  when the functor is). Batch U's kind relations with a shape are read the same way (`If $C$ is with weak limits of
  shape $J$, …`); `a category with weak limits of shape $J$` is not ("unknown noun").
- `the shift functor of $C$ by $a$` (`shiftFunctor C a`, a functor of the sort, of a shifted category over `A`).

Not read (diagnosed, not done; the reason of each row in ckpt-4/stuck.tsv):
- Relations of a functor `F : C ⥤ D` with a category of indices `J` that no functor joins to `C` or `D` (`preserving
  limits of shape $J$`, colimits, reflecting, creating: `PreservesLimitsOfShape`, …, `CreatesColimitsOfShape`):
  drafted, not read (the entries of three types are read only at the categories of two functors that share one, or
  at a type both categories are over). A reader change: read the entries of three types at a functor and every
  category bound (as `Vocab.pairMapsAt` does for matrices), or take the shape as an argument of kind.
- Functors into or out of a category of functors (`Functor.const`, `whiskeringLeft`, `whiskeringRight`, `yoneda`,
  `coyoneda`, `flip`, `curry`, `uncurry`, `evaluation`, `colim`, `lim`, `curriedTensor`, `bifunctorComp₁₂`, …): the
  functors from `C` to `D` are no category a sentence binds (batch U's diagnosis).
- Natural transformations as values (`whiskerLeft`, `whiskerRight`, `Functor.associator`, `leftUnitor`,
  `rightUnitor`, `isoWhiskerLeft`, `NatIso.ofComponents`, `Iso.app`, `NatTrans.op`, `NatTrans.CommShift`,
  `NatTrans.IsMonoidal`, `ihom.ev`, `MonoidalClosed.pre`): left to batch U (its checkpoint 2 reads natural
  transformations; not in the base of this checkpoint).
- Limits and colimits as objects, cones and comparison morphisms (`limit`, `colimit`, `limit.π`, `colimit.ι`,
  `limMap`, `colimMap`, `prodComparison`, `pullbackSymmetry`, `IsPushout.isoPushout`, …): batch U works on limits
  and cones.
- Large categories (`forget`, `forget₂`, `uliftFunctor`, `Equiv.toIso`, representable functors, weighted limits,
  ind-objects): categories in `Type 1` (batch U's design note).
- Functors between opposite categories (`Functor.op`, `leftOp`, `rightOp`, `unop`, `opOp`, `unopUnop`) and
  properties of presheaves (`regularTopology.EqualizerCondition`): batch U's role `functor op` is drafted, not
  certified; entries are read at `(C, D)`, not at `(Cᵒᵖ, D)`.
- Products of categories (`Functor.prod`, `Prod.fst`, `Prod.snd`, `Prod.swap`, `Functor.diag`, `Functor.pi`,
  `Pi.eval`, `MonoidalCategory.tensor`, `externalProduct`, `prod.associativity`), bicategories (associators,
  unitors, `precomp`, `postcomp`), fibered categories (`IsHomLift`, `IsCartesian`, `IsStronglyCartesian`,
  `HasFibers`), enriched functor categories, commutative squares of functors (`CatCommSq`), triangulated and
  homological functors, derived functors (complexes, batch U).
- The data of a chosen structure: the shift isomorphisms (`shiftFunctorZero`, `shiftFunctorAdd`, `shiftFunctorComm`,
  `shiftFunctorCompIsoId`, `Functor.CommShift.commShiftIso`, `ShiftSequence`, `Functor.shift`, `shiftIso`), the
  structure morphisms of a monoidal functor (`μ`, `ε`, `δ`, `η`), Day convolutions and actions of monoidal
  categories, equivalences and adjunctions as data (`Equivalence.symm`, `trans`, `unit`, `counit`, `op`, `refl`,
  `congrLeft`, `Adjunction.homEquiv`, `comp`, `conjugateEquiv`, `Adjunction.CommShift`, `IsMonoidal`), Kan
  extensions as data (`lan`, `ran`, `leftKanExtension`, `IsLeftKanExtension`, units), `reflector`,
  `tensorLeft`, `tensorRight` (a functor as the value of a notion is not read after `Let`, batch U), `ihom`
  (a class on an object).
- The inverse of an isomorphism (`Iso.symm`): isomorphisms are said by their morphism, and the inverse `Y ⟶ X` has
  no value where `f` is no isomorphism.

Skipped: the isomorphism device itself (`Iso.refl`, `Iso.trans`, `Functor.mapIso`, `eqToIso`, `asIso`, `Iso.op`) and
the size-generic classes (`PreservesLimitsOfSize`, `PreservesColimitsOfSize`, `ReflectsLimitsOfSize`,
`ReflectsColimitsOfSize`, `PreservesFilteredColimitsOfSize`) that batch U says at the universe of the categories;
`Functor.EffectivelyEnough` (no prose name of the functor).


# Wave 2, batch Z, checkpoint 5 (2026-12-09): more category theory rows said through the functors of batch U

Read now (tests/GapDeviceZ17 …; no reader change; generator incremental on checkpoint 4): the rows of
/tmp/probe/wave2_ct.tsv by uses after checkpoint 4 that are properties of a functor `F : C ⥤ D` of batch U's sort:
- Properties: `creating finite coproducts` (some such structure), `reflecting finite products`, `reflecting finite
  coproducts`, `reflecting effective epimorphisms`, `preserving finite effective epimorphic families`, `reflecting
  finite effective epimorphic families`, `preserving projective objects`, `preserving injective objects`.
- Nouns of functors: `isomorphism of categories` (`Functor.IsIso`: full, faithful, bijective on objects; `the identity
  functor of $C$ is an isomorphism of categories`), `exponential ideal` (`ExponentialIdeal i`, into a cartesian
  monoidal closed category).
- `preserving the biproduct of $X$ and $Y$` (two objects, with `F` preserving zero morphisms), `preserving the
  biproduct of $f$` (a family `f : J → C` of objects: read at `[J, C, D]`, a map and a functor one after the other, as
  the relations with a diagram of checkpoint 4), `with a pointwise left kan extension along $L$ at $Y$` (right; an
  object `Y` of the target of `L`, read at `[C, H, D]`).
- Functors as values of notions, said in statements about them (`Then the left tensor functor of $X$ is a left
  adjoint.`): `the left tensor functor of $X$`, `the right tensor functor of $X$` (`tensorLeft X`, `tensorRight X`;
  blocked in checkpoint 4, drafted here), `the left unit tensor functor of $C$`, `the right unit tensor functor of $C$`
  (`tensorUnitLeft C`, `tensorUnitRight C`).

Not read (diagnosed, not done; the reason of each row in ckpt-5/stuck.tsv):
- A notion of a functor is read as the subject of a conclusion (`Then the shift functor of $C$ by $a$ is faithful.`),
  not of a hypothesis (`If the identity functor of $C$ is faithful, …`) nor as the argument of a relation (`naturally
  isomorphic to the identity functor of $C$`: the slot takes a variable). After such a notion `faithful` is read and
  `full`, `fully faithful` are not (`Then the identity functor of $C$ is full.` is not read in this base, which batch
  U's notes list as read; `$F$ is full` is).
- As in checkpoint 4: functors into or out of a category of functors (`prod.functor`, `Pi.functor`, `Sigma.functor`,
  ends and coends, `currying`, `flipping`, `whiskeringLeft₃`, `curriedTensorPostPost`, …), natural transformations as
  values (`NatTrans.unop`, `leftOp`, `rightOp`, `NatIso.op`, `ofComponents'`, `ihom.coev`), limits as objects and
  comparison morphisms (`limit.pre`, `colimit.pre`, `pullbackComparison`, `piComparison`, `biprodComparison`, the
  isomorphisms of pullbacks, pushouts, biproducts, kernels and images): these may open with batch U checkpoints 2 and
  3 after the refresh. Large categories (`FunctorToTypes`, `cones`, `cocones`, `sieves`, `forget₂`, presheaves),
  equivalences, adjunctions and Kan extensions as data, bicategories, fibered categories, products of categories,
  shapes of limits (`PreservesBiproductsOfShape`).
- New mechanisms: families of categories (`JointlyReflectIsomorphisms`, `Pi.comap`, `pointwiseProduct`), ordered sets as
  categories (`OrderHom.toFunctor`, `OrderIso.equivalence`, well-ordered shapes, the small object argument), actions of
  a monoidal category on a category and the functors linear for them (`LaxLeftLinear`, `OplaxRightLinear`,
  `LeftLinear`, their structure morphisms), relations of three functors between four categories
  (`PreservesLeftKanExtension`, `PreservesPointwiseLeftKanExtension`: the entries of four types are read only at two
  maps between four distinct types), parallel pairs of morphisms (`IsSplitPair`, `IsCosplitPair`), values that need a
  property of the functor as an instance (`Functor.preimage` of a full functor), graded objects, points of
  Grothendieck topologies, accessibility relative to a universe of cardinals (`Functor.IsAccessible`), derived functors
  in degree 0.

Skipped: the isomorphism device itself (`Iso.unop`, `tensorIso`, `whiskerLeftIso`, `whiskerRightIso`).


# Wave 3, batch T checkpoint 2 (2026-12-09): the family device (bases) and the synonym device

`scripts/mathlib_gap.py` has the kinds `family` (`Module.Basis OrthonormalBasis`) and `synonym` (`MulOpposite AddOpposite
Multiplicative Additive OrderDual Lex ULift`) in `DEVICES`. Read now (tests/GapNewDevT3 …):
- A basis is a family of vectors (`Let $(v_i)_{i\in I}$ be a family of elements of $V$.`) with a property: `$v$ is an
  indexed basis` (`∃ B : Module.Basis I K V, ⇑B = v`, at the types indices, module, ring as `linearly independent`), `a
  real indexed basis` of a real normed space, `an orthonormal indexed basis` of a real inner product space (a finite index
  set). A basis is determined by its vectors (`DFunLike.coe_injective`), so a value at it is taken of the chosen one
  (`Leanify.Types.TBasisAt`, with a default where the family is no basis): `the coordinate of $x$ at $i$ with respect to
  $v$` (`Module.Basis.repr`), `the coordinate sum of $x$ with respect to $v$`, `the basis determinant of $w$ with respect
  to $v$` (`Module.Basis.det`), `the fundamental domain of $v$`, `the lattice floor of $x$ with respect to $v$`, `the
  lattice remainder of $x$ with respect to $v$` (`ZSpan.fundamentalDomain`, `floor`, `fract`), `the basis parallelepiped
  of $v$`.
- An element of a type synonym is said by its value; what is carried along a synonym (`op`, `unop`, `ofAdd`, `toDual`,
  `toLex`, `ULift`, the substructures `Subgroup.op`, the maps `MonoidHom.toAdditive`, `OrderHom.dual`, …) is the same on
  values: skipped as Lean plumbing, with the maps that are a known operation on values (`x⁻¹`, `star`, the transpose,
  `exp`, the powers `x ^ n`) said by that operation.

Skipped for bases: the coordinates as a bundled map or a matrix (`coord`, `equivFun`, `toMatrix`), the matrices of linear
and bilinear maps in bases (`LinearMap.toMatrix`, `Matrix.toLin`, `BilinForm.toMatrix`, `leftMulMatrix`): their entries
are coordinates; bases built from others with the same or transported vectors (`map`, `reindex`, `unitsSMul`, changes of
the ring); the dual basis (the coordinate functions); bases of products and of spaces of maps.

Not read (diagnosed, not done): the bases of a given construction (`Pi.basisFun`, `Module.Basis.ofVectorSpace`,
`gramSchmidtOrthonormalBasis`, eigenvector bases), the Haar measure of a basis, the flag of a basis indexed by `Fin n`,
the linear extension `Module.Basis.constr` (four types), the Galois correspondence into the order dual of the subgroups.


# Wave 3, batch T checkpoint 3 (2026-12-09): the partial bijection device

`scripts/mathlib_gap.py` has the kind `partial bijection` (`PartialEquiv PartialHomeomorph OpenPartialHomeomorph`) in
`DEVICES`. Read now (tests/GapNewDevT4):
- A partial bijection is said by its map with its source and target and by its existence (it is not unique: the
  inverse outside the target is free): `$f$ is a partial bijection from $A$ onto $B$` (`PartialEquiv`), `a partial
  homeomorphism from $A$ onto $B$` (between open sets, `OpenPartialHomeomorph`), `a bicontinuous partial bijection from
  $A$ onto $B$` (`PartialHomeomorph`, the sets need not be open); with its inverse map, then unique: `$g$ is an inverse
  to $f$ as a partial bijection (a partial homeomorphism, a bicontinuous partial bijection) from $A$ onto $B$` (`symm`,
  `invFun`); `$D$ is matched with $C$ by the partial bijection (the partial homeomorphism) $f$ from $A$ onto $B$`
  (`IsImage`).
- The chart at a point of a charted space by its map, domain and image: `the chart at $x$`, `the chart domain at $x$`,
  `the chart image at $x$` (`chartAt`), `$\varphi$ is an atlas chart from $U$ onto $V$` (`atlas`).

Skipped: partial bijections made from others (the composite `trans`, the restriction `restr`, `subtypeRestr`, products,
piecewise, the identity `refl`, `ofSet`) or from a bijection, embedding or injective map with the same map
(`Equiv.toPartialEquiv`, `Homeomorph.toOpenPartialHomeomorph`, `Set.BijOn.toPartialEquiv`), the inclusion of a subset
(`Set.partialHomeomorphSubtypeCoe`), known functions as partial homeomorphisms (`Real.expPartialHomeomorph`, …), the
chosen local inverses of the inverse function theorem, `EqOnSource`, and Lean plumbing (simp projections, `ctorIdx`, the
fields of `ChartedSpace`).

Not read (diagnosed, not done): the concrete partial homeomorphisms of geometry (`polarCoord`, `Complex.polarCoord`,
`stereographic`, `OpenPartialHomeomorph.univUnitBall`, `univBall`, `unitBallBall`), the coordinate changes of manifolds
with corners (`ModelWithCorners.extendCoordChange`), `OpenPartialHomeomorph.lift_openEmbedding`,
`Manifold.IsLocalSourceTargetProperty`, `FiberwiseLinear.openPartialHomeomorph`, `Circle.argPartialEquiv`,
`Unitary.openPartialHomeomorph`.


# Wave 2, batch Z, checkpoint 6 (2026-12-09): natural transformations and limits as values, retried with batch U

Read now (tests/GapDeviceZ19 …; no reader change; generator incremental on main 7d237c1): rows of checkpoints 4 and 5
stuck on natural transformations as values and limits as objects, said with batch U's checkpoints 2-4 (natural
transformations as the morphisms of the category of functors, a limit of a functor said by its point):
- Natural transformations given by notions, read at the categories of two functors one after the other:
  `the precomposition of $\alpha$ with $F$` (`whiskerLeft F α : G ∘ F ⟶ H ∘ F`), `the postcomposition of $\alpha$
  with $H$` (`whiskerRight α H`), `the right (left) unitor of the functor $F$` (`(Functor.rightUnitor F).hom`):
  `Then the precomposition of $\alpha$ with $F$ is an isomorphism.` The words about the morphisms of the category of
  functors `C ⥤ E` are read where a functor from `C` to `E` is bound (`Elab.ensureBuiltSort` reads them at a sort
  once one of its objects is read): with `F\colon C\to D` and `G,H\colon D\to E` alone, `is an isomorphism` of the
  precomposition is not read; the test binds a functor `K\colon C\to E` too. These constants join `SegA.indexed`
  (their Lean meanings take the functors of their natural transformations as implicit arguments).
- The chosen limit and colimit of a functor into a category with limits (colimits): `the chosen limit object of
  $F$` (`limit F`, `Then the chosen limit object of $F$ is a limit of $F$.`), `the chosen colimit object of $F$`,
  `the chosen limit (colimit) morphism of $\alpha$` (`limMap α`, `colimMap α`), `the limit (colimit)
  precomposition morphism of $F$ along $E$` (`limit.pre F E`, an isomorphism where `E` is initial; `colimit.pre`,
  where `E` is final), `the limit comparison morphism of $F$ under $G$` (`limit.post F G`, an isomorphism where `G`
  preserves limits).
- Properties of a functor (rows from rank 354 on): `preserving cofiltered limits`, `preserving pullbacks of coproduct
  inclusions` (of a category with binary coproducts).

Not read (diagnosed, not done; the reason of each row in ckpt-6/stuck.tsv):
- The chosen limit objects of a special shape (`prod A B`, `coprod`, `pullback f g`, `pushout`, `∏ᶜ f`, `biprod`,
  `kernel f`, `image f`, `kernelSubobject f`): not drafted, so their comparison morphisms and isomorphisms
  (`prodComparison`, `pullbackComparison`, `pullbackSymmetry`, `pullbackAssoc`, `kernelComparison`, the distributors,
  `PreservesPullback.iso`, …) are not either; isomorphisms built from proofs (`IsPullback.isoPullback h`).
- The projections of the chosen limit (`limit.π`, `colimit.ι`): a morphism given by a notion is read only as the
  subject of a conclusion, not in a formula (`F(f)\circ\pi_j`); a notation for them would be needed.
- The opposite of a natural transformation (`NatTrans.op`, `unop`, `leftOp`, `rightOp`, `NatIso.op`):
  `\alpha^{\mathrm{op}}` is the opposite morphism of the category of functors.
- Natural transformations between functors with chosen data as instances (`NatTrans.CommShift`,
  `NatTrans.IsMonoidal`), the associator of three functors (four categories), values that need a property of a
  functor as an instance (`Functor.inv` of an equivalence, `preservesLimitIso`), hom sets as types
  (`Iso.homCongr`), subobjects; as before: functor categories, large categories, Kan extensions as data,
  bicategories, fibered and enriched categories, derived functors.

Skipped: the isomorphism device (`isoWhiskerLeft`, `isoWhiskerRight`, `Iso.app`, `HasLimit.isoOfNatIso`: their
morphisms are said above or by batch U's components), constructors from components (`NatIso.ofComponents`), the
natural transformations of the internal hom (`ihom.ev`, `ihom.coev`, `MonoidalClosed.pre`: no property of them to
state), `NatTrans.id` (batch U's `\mathrm{id}_F`), `IsSkeletonOf` (said by `skeletal` and an equivalence).


# Wave 3, batch T checkpoint 4 (2026-12-09): the remaining rows of the class device

Read now (tests/GapNewDevT5): the right transversal of a subgroup (the left one is of checkpoint 1): `the right
transversal representative of $x$ in $S$ modulo $H$` (`Subgroup.IsComplement.rightQuotientEquiv`) and `the additive
right transversal representative of $x$ in $S$ modulo $I$` (`AddSubgroup.IsComplement.rightQuotientEquiv`).

Skipped (118 rows): maps and isomorphisms of quotients, which the representatives already say (the identity on
representatives, maps out of a quotient through a map constant on the classes, induced maps, maps to products of
quotients, the correspondence of substructures, lifts into adic completions, sums over the classes, orbits of powers),
the characters of `ZMod n` given by roots of unity, the cyclotomic character and the Galois groups of cyclotomic
extensions as units modulo `n`, isomorphisms of `ZMod p` with rings of `p` elements, `EisensteinSeries.gammaSet`
(congruences and a gcd), `AEEqFun.LiftRel` and `LiftPred` (almost everywhere on representatives), and Lean plumbing.

Stuck (8 rows): the Fourier transform on `L²` (`Real.Lp.fourierTransform` and its relatives: the extension by
continuity, no formula on representatives), `IsDedekindDomain.selmerGroup` (the valuations of a Dedekind domain), the
transfer into the quotient by the focal subgroup (`Subgroup.transferFocal`, `AddSubgroup.transferFocal`).

Not done (open): `ZMod.stdAddChar`, `ZMod.dft`, `ZMod.LFunction`, `ZMod.completedLFunction` (entries at integer
representatives were drafted, their test claims not yet certified), `ArithmeticFunction.vonMangoldt.residueClass` (its
module `Mathlib.NumberTheory.LSeries.PrimesInAP` has no build trace in the shared Mathlib package).

# Reader capability, batch MN (2026-12-09): the tensor product of two modules

`$M\otimes_R N$` of two modules over a commutative ring of the result (`$m\otimes n$` of two elements, without the
subscript over the one ring of both) binds a type of the article, as `$X\times Y$` does (`Doc.newTensor`,
`Elab.tensorTerm`): a module over `R` with the class `Leanify.Types.MNTensorOf R M N T` (two linear maps to and from
`M ⊗[R] N`) and the statement `MNIsTensorOf` that they are inverse; the translator states the claim at Mathlib's
`TensorProduct R M N` itself (`Translate.builtTensor`, the theorem `MNtensor_built`, role `tensor`). The entries about it
are written for the tuples `[T, R, M, N]` and for two tensor products `[X, Y, R, M, N, M', N']` (and the shorter ones),
and are read where a sentence binds a tensor product (`Vocab.tensorsAt`). `scripts/mathlib_gap.py` has `TensorProduct`
among the readable heads: 293 rows opened (open 4370 → 4663, blocked 29301 → 29008). Read now (tests/GapTensorMN1): the
pure tensor (`TensorProduct.tmul`, role `tmul`), `$f\otimes g$` and `the tensor product of the maps $f$ and $g$`
(`TensorProduct.map`, role `tensor map`), `the right tensoring of $f$` / `the left tensoring of $g$` (`rTensor`,
`lTensor`), `the factor swap of $t$` (`comm`), `the left unit contraction of $t$` / `the right unit contraction of $t$`
(`lid`, `rid`), `the comultiplication of $a$` of a coalgebra, `the multiplied-out value of $t$` of an algebra
(`LinearMap.mul'`), `the left inclusion of $a$` / `the right inclusion of $b$` of two algebras
(`Algebra.TensorProduct.includeLeft`, `includeRight`, as maps into the module tensor product).

Skipped as the same function as a row read: `TensorProduct.mk`, `congr`, `LinearEquiv.rTensor`, `lTensor`, and the
algebra-hom versions (`Algebra.TensorProduct.map`, `comm`, `lid`, `rid`, `includeLeftRingHom`, `lmul'`, `rTensor`,
`lTensor`, `Bialgebra.comulAlgHom`).

Not read (stuck, by what they need): the tensor product as an algebra (its multiplication); base change and the algebra
tensor module (`A ⊗[R] M` as an `A`-module, `AlgebraTensorModule`, `baseChange`, `IsBaseChange`); bilinear maps
(`lift`, `curry`, `uncurry`, `mk` as a bilinear map); three and four factors (`assoc`, `leftComm`,
`tensorTensorTensorComm`: tuples of eight or more types); the dual module (`dualTensorHom`, `contractLeft`); normed
tensor products (isometries, continuous maps); quotients, submodules and subalgebras tensored; families and products of
factors (`piRight`, `prodLeft`); matrix and polynomial algebras as tensor products; bases of the tensor product.

Checkpoint 3 (reader, tests/GapTensorMN2): a bound tensor product `$A\otimes_R B$` of two algebras over `R` is an algebra
over `R`, and `$A\otimes_R M$` of an algebra and a module is also a module over `A` (base change). Two roles of the
vocabulary, `tensor algebra` (`MNIsAlgTensorOf`: the map to `A ⊗[R] B` is multiplicative) and `tensor base change`
(`MNIsBaseChangeOf`: it is `A`-linear), each with the classes it asks of the factors and gives the tensor type;
`Doc.newTensor` adds them where the article's classes give what they ask, and `Translate.builtTensor` drops their
statements by `MNalgTensor_built`, `MNbaseChange_built`, so the claim is stated at Mathlib's type with Mathlib's
instances. Read now: `Submodule.baseChange` (`the base change of $p$`); the multiplication of `A ⊗ B` and the scalar
multiplication by `A`. Readings that change: only those of a tensor product of algebras (in the test articles,
`GapTensorMN1`).

# Reader capability, batch MN (2026-12-10): finitely supported maps and direct sums

Two devices of `scripts/mathlib_gap.py` (`finitely supported`: `Finsupp`, `DFinsupp`, `DirectSum`; `disjoint union`:
`Sigma`, `PSigma`) open 441 rows (open 4663 → 5104, blocked 29008 → 28567). A finitely supported map `X →₀ M` is said by
its function (`MNIsFinsuppOf f`: `∃ g : X →₀ M, ⇑g = f`), and an operation of `Finsupp` through the unique `g`
(`MNfsOf`), with a domain that asks that the argument be finitely supported. An element of `Π₀ i, M i` or `⨁ i, M i` is a
finitely supported section `I → M` of the family given as one type (`TypeFamilyOf`, batch L; `MNIsDfOf`, `MNdfOf`).
Read now (tests/GapFinsuppMN1): `Finsupp.single`, `support` (`the finite support of`), `update`, `erase`, `filter`,
`neLocus` (`the disagreement set of`), `sum` (and `Finsupp.degree`, the same), `prod` (`the product of the nonzero values
of`), `mapDomain` (`the pushforward of $f$ along $v$`), `linearCombination`; `DFinsupp.single`, `DirectSum.of`,
`DFinsupp.support`, `erase`, `update`, `filter`, `neLocus`; `Set.sigma` (`the portion of $T$ over $S$`).

Skipped (55): the device itself (`ofSupportFinite`, `onFinset`, `equivFunOnFinite`, the coercions to functions, the
equivalences of `Finsupp` and `DFinsupp`), evaluation (`lapply`, `DirectSum.component`), bundled forms of the rows read
(`lsingle`, `DirectSum.lof`, `lmapDomain`, …), `Finsupp.mapRange` (the composition `g\circ f` with `g(0)=0`), and
`Finset.sigma` (as a set, `Set.sigma`).

Not read (368, by what they need): `X →₀ M` or `⨁ i, M i` as a type of the article (maps out of it, its bases, its
submodules `Finsupp.supported`, decompositions `DirectSum.Decomposition`, tensor products with it, finite sets of
finitely supported maps); a change of the domain by an embedding or a subtype (`embDomain`, `comapDomain`,
`subtypeDomain`); maps on products or dependent pairs (`curry`, `split`, `sigmaCurry`); sums over a section with values
in another type (`DFinsupp.sum`, `sumAddHom`); operations with a second family (`DFinsupp.mapRange`, `zipWith`);
types `Σ i, A i` built by the reading and maps or equivalences between them (`Sigma.map`, `Equiv.sigma*`); lists and
multisets of dependent pairs (`List.NodupKeys`, `keys`); families of categories; block-diagonal matrices of a family.

# Wave 1, batch WZ, checkpoint 4 (2026-12-10): what the dual spaces and the domains left open

- The dual lattice `LinearMap.BilinForm.dualSubmodule` (15 uses) and its two maps: needs an `R`-module that is a
  vector space over a field `S ⊇ R` with `IsScalarTower R S M`, which a sentence cannot bind.
- Quotients and duals as types: `Submodule.dualPairing`, `dualCopairing`, `dualQuotEquivDualAnnihilator`,
  `quotDualCoannihilatorToDual`, `Module.Dual.eval`, `Module.Dual.transpose` (the last two would be values `x ↦ (φ ↦
  φ x)` and `φ ↦ φ ∘ f` over a noun `linear form` of maps `M → R`, if the ledger wants them).
- `InnerProductSpace.continuousLinearMapOfBilin` (9 uses): the vector `B♯ x` with `⟪B♯ x, y⟫ = B x y` on a real
  Hilbert space; needs a noun `continuous bilinear form` and the conversion from `E →L[ℝ] E →L[ℝ] ℝ` to
  `E →L⋆[ℝ] E →L[ℝ] ℝ`.
- Monotone sequences in a preordered type (`$s$ is monotone` is not read of a sequence).
- Earlier backlog items of checkpoint 3 stand (QuadraticMap.Equivalent, sesquilinear forms, forms over ordered rings,
  continuous bilinear maps as arguments, Basis.multilinearMap).

# Reader capability, batch MN (2026-12-10): the disjoint union of a family of subsets

`$\bigsqcup_{i\in I}A_i$` of a family `(A_i)_{i\in I}` of subsets of a set `X` binds a type of the article
(`Doc.newSigma`, `Elab.sigmaParts`): a family of sets over `I` given as one type (`TypeFamilyOf`, batch L) with a map
into `X` (the class `Leanify.Types.MNSigmaValOf`) and the statement `MNIsSigmaOf` (role `sigma`) that the map
`z ↦ (i, x)` is injective with the pairs `x ∈ A_i` as its values. The translator states the claim at Mathlib's
`Σ i, ↥(A i)` (`Translate.builtDomain`, the theorem `MNsigma_built`); a description of an element of such a type
(`the copy of $x$`) is written with `Classical.epsilon` and the element of a variable of the claim before it
(`Translate.term`, `.the`). Read now (tests/GapSigmaMN1): `the underlying element of $z$`
(`Function.Embedding.sigmaSet`), `the copy of $x$ at $i$` (`Function.Embedding.sigmaMk`), `the copy of $x$`
(`Set.unionEqSigmaOfDisjoint`). Skipped as the same function: `Set.sigmaToiUnion`, `Equiv.sigmaFiberEquiv`,
`Set.biUnionEqSigmaOfDisjoint`.

Not read (by what they need): maps and equivalences between two disjoint unions (`Sigma.map`, `Equiv.sigmaCongr*`,
`Equiv.sigmaAssoc`, entries over two built types); `Σ` of a constant family as a product (`Equiv.sigmaEquivProd`);
lists and multisets of dependent pairs; finitely supported maps on `Σ` (`Finsupp.curry`, `split`); orders on `Σ`
(`Sigma.Lex`).

# Unblock, wave 1, integration 1 (2026-12-15): what the batches VD, VA and QA left open

Batch VD (categories, homological algebra, schemes):

- `ComplexShape.Embedding.AreComplementary`: an entry about three types with two maps into one of them (`I → K`,
  `J → K`) is not read (`Elab.ensureMaps` reads triples for maps from one type, or one after the other). Design: read
  `[a, b, c]` and `[b, a, c]` also when `a → c` is bound and then `b → c`.
- Open sets and sections of a scheme as sorts; complexes of an arbitrary shape; families of morphisms between the terms
  of complexes; pseudofunctors.
- Short complexes of a category as a type of the article (then `ShortComplex.Homotopy`), simplicial objects of a
  category (then `Splitting`), families with two indices (then `GlueData`).
- Not read: `the object of $X$ in degree $n$ is isomorphic to …` with `$p-n$` or a chain restriction inside. `$M$ is equal to
  the chain restriction of $K$ below degree $p$` is.

Batch VA (bundled maps, partial linear maps, points of a scheme):

- An equation of two morphisms whose ends are equal only by a hypothesis (`$p$ is equal to the residue map at $x$` with
  `$R$ is equal to the stalk at $x$`) is read but has no Lean statement: the translator refuses it. `Let $R$ be the stalk at
  $x$.` is not read.
- Points of other objects than a scheme (`TopCat.carrier`); the words about a morphism of rings need a morphism with its
  signature in the text.

Batch QA (affine subspaces, representations, elements of algebras, p-adic numbers):

- (Corrected in 0.15.0.) `Let $M$ be a finitely generated $R$-module.` is read as `AddMonoid.FG M`, finitely generated as a monoid under addition,
  not as `Module.Finite R M` (the entry `kindAdj phrase!"finitely generated" (K0 + 47)` of Types.lean, older than this
  batch). That is not the meaning of the sentence, and docs/writing.md has it as an example.
- `a noncommutative polynomial over $K$ with variables in $X$` over a field was not read in one probe (`type mismatch`); over a
  commutative ring it is.
- `rational function`, `word` of a free group and `linear functional` are not read in these places; the entries say
  `rational fraction`, `reduced word`, `linear form`.

# Unblock, wave 1, integration 2 (2026-12-15): what the batches QC and QT left open

Batch QC (cardinals, ordinals, ZFC sets, subgraphs, automata, formal languages, first-order logic):

- A defect of the reader: a claim that has only the notation of a sort (`Then $(\alpha+\beta)+\gamma=\alpha+(\beta+\gamma)$.` for
  ordinals) is read by the checker, but `#leanify_semantics` fails on it (`a type that the article binds … is stated by the
  translator, not here`). With one word of the vocabulary in the claim it builds. The constant of a method is `Tm.const`, so
  `Tm.typed` is false. Fix: `Tm.typed` is true of a variable whose type is a constructor of the vocabulary.
- Notation for a closed sort by itself: cardinals and ordinals have an argument that says nothing (`QCCardinalOf ℝ`).
- Numerals and `\aleph_0` as cardinals and ordinals; a sort as the domain of a signature (`f\colon\mathrm{Ord}\to\mathrm{Ord}`)
  and as the type of a family.
- The vertices of a subgraph as a type (`SimpleGraph.Subgraph.coe`, 103 uses), automata with states in a product or in the
  power set; maps of first-order languages; `M^I` as the domain of a signature.
- Readable, not written yet: 23 rows, first `Hindman.FP`, `Hindman.FS`, `NNRat.num`, `NNRat.den`.

Batch QT (manifolds, filtrations, cones, distributions, completions):

- `f\colon\mathbb{R}^I\to\mathbb{R}` as a signature; a product with `\mathbb{R}` as a type (then `condCDF`).
- Vector bundles other than the tangent bundle; affine connections on the tangent bundle (no change of the reader).
- Locally ringed spaces, presheafed spaces and measurable spaces as objects of large categories; the hyperreal numbers: sorts,
  no change of the reader. `L^p` as a type of classes of functions.
- `Let $A$ be the minimal tensor product of the cones $C$ and $D$.` is not read (`$A\subseteq M\otimes_R N$` has to be bound first).
- Some claims of the test articles say little (`localinvariant` and `henstock` are near tautologies): they test that the phrase is
  read, not that its meaning is right.

# Unblock, round 1, integration 3 (2026-12-15): what the batches JD and JB left open

Batch JD (categories built from a category, graded objects, actions, subgroupoids):

- Done in 0.14.0: a built category at an end of a functor (`Let $T\colon\mathrm{Kar}(C)\to C$ be a functor.`), built types of two
  arguments and of built types (`\mathrm{Join}(C,D)`, `\mathrm{Kar}(\mathrm{Kar}(C))`; not `C\star D`).
- Built types in `Type 1` (`FormalCoproduct`, `Mat_`, `Ind`), bicategories and pseudofunctors, the large categories (`Cat`, `Grpd`).
- A defect of the reader: `Let $C$ be a pre-galois category and let $E$ be a fibre functor over $C$. Then $C$ is a galois category.` is
  read without `$E$`, since a bound type that the claim does not name is left out with its classes. The reading is stronger than
  the sentence. Either the type stays in the claim, or the report names the letters that it left out. (Done in 0.13.0,
  agent RD: the type stays.)
- Continuous actions: no change of the reader. (`Center(C)`, the free monoidal category, gluing data and the subobject classifier came with
  checkpoint 2; differential objects and fundamental groups of Galois categories wait for the reader, see integration 5.)

Batch JB (upper half plane, periods, angles, spheres, vector measures, outer measures, seminorms, compactifications, boxes):

- Reader: the entries about two types are read only after a map between them, so `Let $f$ be a continuous flow of $T$ on $X$.` is not
  read. In `headOf`, a noun with two complements that name two types would read them first (`ensureMaps`).
- Reader: `f\colon\mathbb{R}^I\to E` as a signature (the box integral, 125 uses; also named by batch QT).
- Reader: a notion whose value is a measure is not read in `Let $\mu$ be the …`; the article binds a measure and supposes the equation.
- No change of the reader: cusps of a group with the projective real line as a sort, vector measures with a scalar density, the sort of
  `RCLike` fields, the sorts with a category (`Profinite`, `LightProfinite`, `CompHaus`, `ProfiniteGrp`, `SemiNormedGrp`, `TopPair`).

# Unblock, round 1, integration 4 (2026-12-16): what the batches JA, JC, JE and JF left open

Batch JA (monoid algebras, Hahn series, free products, infinite places, continued fractions, congruences, low cohomology):

- Reader: `\mathrm{Rep}_K(G)` as a category of the article, an operator with two type arguments (45 stuck rows). Then induced
  representations and `$H^n(G,A)$` as an object of the modules.
- Reader: a finitely supported family on `G\times G` with values in `V`; the entries read at the components of a product type.
- Reader: a sort of two types compares the classes of its first type with the classes that the type is bound with, not with what these
  imply: `a free product element of $G$ with $H$` is not read where `$G$` is an abelian group.
- Reader: `Fin n` and `K^n` as types of the article; entries about four types (`KaehlerDifferential.map`); a binder for a tuple whose parts
  make one structure (`WeakFEPair`, `Algebra.Extension`).
- Reader: `If A, B and C, then` with commas is not read, `If A and B and C` is. The plural of a noun with two complements is not read.
- No change of the reader: Hahn series with partially ordered exponents; nonempty words as a sort (`FreeSemigroup`); 863 rows of
  `rows-left.tsv` of checkpoint 2, all used fewer than ten times.

Batch JC (matroids, multigraphs, relations, partial maps, words, monomial orders, quivers):

- Reader: a directed system, a family of maps with two indices and a condition on them (`DirectedSystem`, 294 uses).
- Reader: `a partial function on $X$` is not read, since `function on $X$` is taken for a map into the real numbers first (`fixedBefore`);
  the noun is `partial map` until then.
- Reader: `Let $N$ be the contraction of $M$ by $A$.` for an object of a sort.
- Reader: two nouns with the same words and the same type of object, told apart by their complement alone (`independent set in $G$`,
  `of $M$`): the later one is taken.
- Reader: an adjective takes a formula as its argument, not a phrase (`$A$ is independent in the restriction of $M$ to $B$`; also named by JE).
- Reader: the entries about two types at `[X, X]` without a map of `X` to itself, and at the triples of a chain of objects.
- A defect of the reader: a hypothesis about letters that the conclusion does not name is left out without a message (`let $F$ be a quiver covering
  on $V$ with values in $W$. Then $V$ is thin.`). It is the defect that batch JD found. (Done in 0.13.0, agent RD.)
- No change of the reader: truncations with an index in `ℤ ∪ {-∞, ∞}` (the t-structures of JE are there now), `Quiver.Symmetrify`,
  `SmallQuiver` with its arrows in `Type`.

Batch JE (simplicial objects, triangles, t-structures, derived categories, spectral objects, preradicals, snake diagrams):

- Translator, before more entries have morphisms as values: `If $f$ is the first morphism of $T$` with `$f\colon A\to B$` is read, and its Lean
  statement is refused, since the ends differ. The equality of the two with their ends is the right statement. Until then the articles say
  `is equal as a morphism to $f$`, which no author writes. (Done in 0.13.0, agent RD: `is`.)
- Reader: `Elab.ensureBuiltSort` does not look for properties (`HasZeroObject`), so the derived category is not read as a triangulated
  category, and its triangles are a sort of their own. About ten lines.
- Reader: triangles in `C^{\mathrm{op}}`; a family of objects of a sort; `$X_n$` with a letter `n` is read as a name.
- Reader: an entry whose domain uses a constant that needs a class of the sort is left out without a message.
- No change of the reader: homotopy categories as sorts.

Batch JF (sites, sheaves, Weierstrass curves, more large categories):

- Reader, small: `$W$ has good reduction over $R$` is not read; `is of good reduction over $R$` is. (Done in 0.13.0: `has` is read.)
- Reader: functors between large categories (most of the rows left of `MonCat`, `AddMonCat`, `AddGrpCat`, `TopModuleCat`).
- Reader: the words about a morphism of a large category are read only after a morphism of it was bound. So an earlier lemma decides
  whether a sentence is read, which the author cannot see.
- Reader: entries about three types where no map leads to the third (`HasSheafCompose`); values that exist only under a condition (`sheafifyLift`).
- No change of the reader: a gluing datum over a type of indices; 158 rows about the concrete large categories were not looked at.

Wording that no author uses and that should change before more articles have it:
`$A$ is covering $B$ up to $U$` and `$S$ is dynamically covering …` (JC: verbs), `$f$ is admitting a cech nerve` (JE), `$p$ is with
the representative vector $v$` (JA), `is equal as a morphism to`, `is isomorphic as a triangle to` (JE), `$S$ is of maximal rank as a system of
units`, `$v$ is ramified as a place over $k$` (JA), `$I$ is proper as an order ideal`, `$e$ is attached as a loop to $x$ in $G$` (JC),
`$F$ is dense as a subsite for $J$ and $K$`, `with a weak sheafification in $A$` (JF), `free product element`, `trivial extension element`, `mixed vector`
(JA). `Let $M$ be a matroid on $X$` and the words of the curves, of the triangles and of the simplicial objects are as authors write them.

# Unblock, round 1, integration 5 (2026-12-16): what the second checkpoints of JA, JB, JC, JD, JE and JF left open

**A wrong reading, corrected in 0.13.0** (agent RD and its merge). For elements of a type that the article binds, `$x(y+1)^2$` was read as
`$(x(y+1))^2$`, without a warning. No article had the form. The merge found four more of the same kind, also for real numbers, and corrected them:
`$x(y(z+1))^2$` was `$xy(z+1)^2$`, `$\sqrt{x(y+1)}$` was `$x\sqrt{y+1}$`, `$\{x(y+1)\}^2$` was `$x(y+1)^2$`, and `$n(n+1)!$` was `$(n(n+1))!$`.
Test: `tests/BracketPowers`.

Reader, verbs and nouns of the vocabulary (the reason for most of the stiff phrases):
(The first item is done in 0.13.0, agent RD: a verb says the adjective of the vocabulary that begins with its form on -ing. This integration had replaced
those adjectives; the merge put seven of them back beside the new wordings, `vanishing at …`, `remaining bounded at …`, `tending to $c$ at …`, `containing the
isomorphisms`, `generating $J$`. Still to do the same way: `touches the sphere …`, `covers the final object for $J$`, `admits a cech nerve` as `admitting`,
`exhibits`.)

- A verb of the vocabulary has at most three words, no article word and one object at the end. So these are not read: `$f$ vanishes at the infinite cusp`,
  `$f$ tends to $c$ at …`, `$A$ touches the sphere with …`, `$\nu$ has density $f$ with respect to $\mu$` (JB), `$R$ tends to $\mathcal{G}$ along $\mathcal{F}$` (JC),
  `$K$ contains all isomorphisms`, `$X$ covers the final object for $J$` (JF), `$a$ exhibits $G$ as a fundamental group of $C$` (JD). Change: after the
  subject, try the longest phrase of the vocabulary that begins with the verb, with its words and formulas in their places. The base form (`does not contain`)
  should come with the first entry; JF wrote it as a second entry.
- `$f$ admits a cech nerve`: the reader looks for the noun after `admits` first (JE). `$K$ generates $J$` is taken by the rule for generating sets (JF);
  `$F$ is injective on objects` by the rule for `injective on $A$`, `$f$ commutes with the actions $r$ and $s$` by that for `commutes with` (JD).
- `Let $p$ be the uniform probability mass function on $A$.` is refused, since `function on $A$` is a noun of the core. The longest phrase should win (JB; JC has the same
  defect with `partial function on $X$`).
- A noun whose complement is of a type over two types (`a bond $F$ of $G$`) is not read: `pairEntries` looks only at the type of its objects (JC).
- `Let $f\colon A\to B$ be an augmentation of $X$.`: a noun of morphisms with a complement, in the binding of a map (JE).
- The complement of a noun may not have a word that ends other nouns: an entry with `of the group $G$` made every noun that ends in `group` unreadable in all
  articles of the field. `glossary --bundles` could refuse such an entry (JA).

Reader, other:

- `$x\in y$` for two ZFC sets: `y is not defined: sentence not checked`, though `y` was bound. The article says `$x$ is belonging to $y$` (JC, QC).
- `Doc.newBuilt` asks for the classes of a built type without the properties (`HasZeroObject`): one line, then `\mathrm{Diff}(C)` (differential objects) is there;
  its entries, article and proofs are in JD's checkpoint 2, switched off (`GapCatJD22`). `\mathrm{Dial}(C)` waits for the same line: its category asks for
  `HasPullbacks` (5 heads, 13 rows). The line is `let have_ := (← Elab.classesOf k) ++ (← Elab.propsOf k)` in `newBuilt` (JD, design 11).
- A phrase as the subject of a verb, or on the right of `is left adjoint to`: the six claims `mapadj…` of JD say only that a functor is a left adjoint, not of which functor.
- Morphisms with different ends (14 rows wait for `$f$ is the first morphism of $T$`), families of objects of a sort, functors between categories of spaces (29 rows).
- The vocabulary about morphisms of a sort, and about classes and topologies of schemes, is read only after a letter of the sort was bound (JE, JF).

Wording that no author uses (second checkpoints): `the value with zero at $x$ of $f$`, `the zero-extended copy of $g$`, `the total of the ordered formal sum $c$`, `the laurent value of $v$ at $x$ under $f$`,
`equivalent as an additive valuation to`, `a ring with a compatible action of $G$`, `module coefficient`, `module monomial` (JA); `$f$ is zero at the infinite cusp` and `$f$ is convergent to $c$ at …`
(better than the participles, but an author writes `vanishes` and `tends to`), `at the point of external tangency of …`, `uniform convex weights` (JB); `the largest lower subset of $A$ without $x$`,
`top-reducible modulo $B$ for $\preceq$`, `the diagonal line over $s$ with coordinates in $A$` (JC); `$a$ is compatible with the morphisms of $C$`, which says more than its words: `a` is an
action on each fibre too (JD); `the edge between $i$ and $j$ in dimension $n$ of the simplex category`, `iterated zeroth face morphism`, `the augmentation of $X$ over the terminal object`,
`isomorphic as an object to` (JE); `the Weierstrass curve with coefficients $a$ and $b$ and $c$ and $d$ and $e$` (commas are not read), `the finest Grothendieck topology with $F$ as a sheaf`
(JF). `cech` has no accent.

Skipped, and still notions that an article states (to be opened again): the presentation of the simplex category by generators and relations (`SimplexCategoryGenRel`, 6 rows of JE),
the inclusion of the normalized Moore complex into the alternating face map complex (`inclusionOfMooreComplex`, JE), the relative homology as a functor of the pair
(`SSetPair.homologyFunctor`, JE). (Done: all three are read since the third checkpoint of JE.)

# Merge of RD (0.13.0): what the probes left open

- `$fg(x)^2$` for two maps `f`, `g` of a type to itself is read as `$f(g(x)^2)$`, and `$fg(x)$` as `$f(g(x))$`: doubtful, since an author may mean the product of
  the two maps. Older than 0.13.0. Refusing it would be safer.
- `$x(2)^2$` and `$x(n+1)^2$` of a ring element are refused, as `$x\cdot2^2$` is: a power of a numeral is not read in a ring that the article binds.
- `$P$ does not lie over $p$` is refused: the vocabulary has `lies over $v$` (ideals) and `lying over $v$` (objects), two first words for one verb.
- `$[x(y+1)]^2$`: square brackets are not read as parentheses.
- (Reported since 0.15.0.) An object with a condition that is about nothing in the claim is left out without a message (`Let $z\in\mathbb{R}$ with $z^2<0$. Then $1=2$.`).
  The claim is stronger than the sentence. A line in the reports would help the author who cannot prove it.
  JF met it with a hypothesis: `Let $f\colon R\to R$ be a map. Suppose that $f$ is bijective. Then $X$ is isomorphic as an object to $Y$.`

# Unblock, round 1, integration 6 (2026-12-16): what the third checkpoints of JB and JF left open

**A wrong reading, corrected in 0.15.0** (`tests/ModuleAdjectives`: `finitely generated module` is `Module.Finite`, `finite module` is refused and the warning names the two
meanings; the same for the other adjectives that were said of a part of the structure). It was: `Let $R$ be a commutative ring and let $M$ be a finitely generated module over $R$.` is
read with `AddMonoid.FG M`, generated as an additive monoid, and not with `Module.Finite R M`. `Let $M$ be a finite module over $R$.` is read with `Finite M`, a
finite set. There is no warning. The adjectives of an additive monoid and of a type are taken before the noun `module`. `finite-dimensional module over $R$`
gives `Module.Finite`. No test article has the sentence. This one comes before all others below, since the statement is another one.

Reader (JB, defects R1 to R9 of its designs; each sentence is refused if nothing else is said):

- R2, to repair first, and more general than the item of JF in integration 4: `isomorphism`, `epimorphism` and `monomorphism` at a built sort are read only after a
  sentence of the article has bound a morphism of this sort (`Elab.ensureBuiltSort`). `Let $M$ and $N$ be smooth manifolds. Let $f\colon M\to N$ be a diffeomorphism. Then the
  morphism of locally ringed spaces of smooth functions induced by $f$ is an isomorphism.` is refused in an article that binds no locally ringed space. `is an
  open immersion` is read. So an earlier result decides whether a sentence is read.
- R4, a fault of the checker: `Suppose that $f$ is a split epimorphism.` at a built category is read, and then the Lean file fails (`YIsSplitEpiOf is not stated for the type …`).
  The checker has to refuse it. (Reported by JB, not repeated.)
- R1. A letter for an object or a morphism of a built category that a phrase gives: `Let $T$ be the Stone-Cech compactification of $X$.`, `Let $p$ be the projection of $S$
  onto its finite quotient of level $n$.` The articles say the phrase where it is used, or `If $X$ equals the …`.
- R9, the same with a property: `Let $g$ be the morphism to $H$ from the profinite completion of $G$ that extends $f$.`
- R3. Arithmetic and order at a built field: `Let $x$ and $y$ be hyperreal numbers. Then $xy=yx$.`, `$x<y$`, `$-x$`, `$x^{-1}$`. JB found `$x+y$` read; `Then $x+y=y+x$.`
  was refused at the integration.
- R5. `and` inside a phrase of a hypothesis splits the sentence: `If $P$ equals the topological pair of the whole space and its subset $A$, then …`.
- R6. A set that a phrase or a formula gives, on the right of an inclusion: `$A$ is contained in the skeleton of dimension $n$ of $K$` and
  `$A\subseteq\bigcup_{i\in I}U_i$`. `Let $B$ be the skeleton …. Then $A\subseteq B$.` is read.
- R7. `Let $(\rho_i)_{i\in I}$ be a family of maps from $X$ to $\mathbb{R}$.` is refused (a family of maps into a type of the article is read);
  `Let $\rho_i\colon X\to\mathbb{R}$ be a map for every $i\in I$.` is read.
- R8. `Suppose that $\lim_{n\to\infty}a_n=0$.` gives a meaningfulness that nobody can prove: the existence of the limit should be part of the hypothesis. `Suppose that
  $a_n\to0$ as $n\to\infty$.` is read well.

Reader (JF, designs 14):

- `Let $X$ be an object of the category of groups with zero.`: the noun ends before `with`. So the sort of `GrpWithZero` was left out.
- `If $D$ is the base change of $C$ along $f$, then …` is not read for a change of variables `$C$`; `$D$ equals the base change of $C$ along $f$` is. Two entries
  have the phrase.
- A phrase after `to` or `under`: `$X$ is isomorphic as an object to the restriction of scalars of $Y$ along $f$`, `the image of $W$ under the product of the changes of variables
  $C$ and $D$`. Only a letter is read there. (The adjective of JC and JE in integration 4, for two more forms.)
- A commutative ring that a sentence binds is not a semiring for the entries about semirings, and an additive abelian group is no additive semigroup: `Let $M$ and $N$ be commutative
  rings. … $g\colon X\to Y$ in the category of commutative semirings is induced by the homomorphism $f\colon M\to N$.` The articles bind commutative semirings apart.
- `Let $X$ be an object of the category of modules over $R$. Then $X$ is a zero object.` (also `terminal object`, `the image of $f$`): the constants about a category at universe 1,
  and the entries of the parameter `P` read at the sorts that have a category (JF, design 12; 111 stuck rows).

Rows with a mark that should be looked at again (found in a sample of 40 skips; the marks are not changed):

- `Topology.RelCWComplex.map` and `Topology.CWComplex.map` (JB, skip): it is the characteristic map of a cell, which every article on CW complexes names. The note takes it for an image of the complex.
- `TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding` (JB, skip): the correspondence of the irreducible closed subsets of an open subspace is a statement of
  articles. The note is about sets with two adjectives.
- The notes of `Profinite.Nobeling.ι` (an embedding in one proof) and `Complex.UnitDisc.mk` (a constructor) give the reason of another row; the skip is right.

Wording that no author uses (third checkpoints): `the covering map of the canonical extremally disconnected cover of $S$`, `coequalizer object of $f$ and $g$`,
`object of the category of norm-nonincreasing homomorphisms of seminormed groups` (a category named by its morphisms), `image point of $x$ under $f$`, `the topological pair of
the whole space and its subset $A$`, `the hyperreal number of the sequence of natural numbers`, `cell boundary of $K$`, `the canonical morphism to $P$ from the pair of its first space and the empty space` (JB); `object of the category of … given by $M$` (both),
`the free object of the category of modules over $R$ on $M$` (an author writes `the free module on $M$`), `$X$ is isomorphic as an object to $Y$`, `the admissible change of variables with parameters $u$, $r$, $s$ and $t$`,
`class of morphisms determined by $P$ over affine targets`, `class of morphisms in $P$ with affine target`, `the change of variables that takes $W$ to normal form for characteristic three` (JF).

# Unblock, round 1, integration 7 (2026-12-16): what the third checkpoints of JA, JC, JD and JE left open

Each sentence below is refused, except one that is read without a hypothesis (JA, the last but one of its reader items). Those marked + were tried with the merged checker (0.13.0) and are refused there; the others are as the teams
report them.

Reader (JC, design D13):

- + A map with its signature and a noun with a complement: `Let $c\colon X\to K$ be a proper coloring of $G$.`, `let $l\colon X\to Y$ be a lower adjoint of $u$`. The articles say
  `let $c\colon X\to K$ be a map. Suppose that $c$ is a proper coloring of $G$.` (The same form as JE's augmentation in integration 5, for maps of sets.)
- + `is a subset of` and `is a subgraph of` before a phrase: `$A$ is a subset of the Boolean subalgebra generated by $A$` gives `unknown noun: a subset`. With a letter on the right it
  is read. `$H$ is a subgraph of $G$` of two simple graphs on one set has no reading at all.
- + The right side of `if and only if` may not be a modifier or a verb: `$y$ lies in the lower class of $c$ if and only if $y\le x$`, `$x\in L$ if and only if $x$ belongs to $y$`
  (ZFC sets). With `$x$ belongs to $L$` on the left the second is read.
- An argument at the end of the first clause takes the `and`: `If $f$ equals the zeta function of $X$ over $R$ and $x\le y$, then …`. With the clauses in the other order it is read. (The
  relative of R5 in integration 6.)
- `If …, then $B$ is a Boolean subalgebra of $X$.`: a noun over a whole type with its complement is read after `Then`, not after `If …, then`.
- A modifier that begins with an article: `$A$ is an edge meeting $B$ in $H$` is looked up as a noun.
- Nouns with `function`, `map` or `family` in them: `an incidence function on $X$ with values in $R$`, `the map pieced together from $f$ along $A$`. (The defect of `partial function`,
  integrations 4 and 5.)
- + `$x^{\prime}$` as a letter: `unknown notation \prime`. `$x'$` is read.
- A fault that should be looked for first: `$A$ is paired with $B$ in a formal concept of $R$` is read in `tests/GapCutsJC2`, and has `several meanings (in types)` in one file
  with the other 98 results of the batch, although there is one entry. It looks as if the entries about a pair of types were added twice. So earlier results decide
  whether a sentence is read.

Design (JC, D14): a first-order language, its arities and its structures as parameters (129 rows, `Structure.RelMap` and `Structure.funMap` with 69 uses each): `Let $M$ be a structure of
the language $L$.` needs a class of a type over an object of a sort, and the symbols of $L$ as a sort with the arity as a notion. The operations of a valued constraint problem are of the
same kind.

Reader (JD, designs 11 and 12; 11 is at `Doc.newBuilt` in integration 5):

- A long list of `let … be a functor` in one sentence is refused, the same list in two sentences is read: `Let $K$, $L$, $A$, $B$ and $T$ be categories, let $F\colon A\to T$ be a functor, let
  $G,H\colon B\to T$ be functors, let $P\colon K\to A$ be a functor, … and let $\alpha\colon U\to V$ be a natural transformation.` A limit on the length should say that it is one.
- + A natural transformation between composites: `Let $\alpha\colon F\circ P\to G\circ Q$ be a natural transformation.`, `$\alpha\colon\mathrm{id}_C\to\mathrm{id}_C$`. The articles name the
  composites with letters. This is how every article on commutative squares of functors writes, so it comes before the others of this list.
- + A morphism between values of two functors: `Let $a\in A$ and $b\in B$, and let $f\colon F(a)\to G(b)$ be a morphism.`
- `If the underlying bimonoid object of $P$ in $\mathrm{Bimon}(C)$ is isomorphic as an object to the underlying bimonoid object of $Q$ in $\mathrm{Bimon}(C)$, then …` (a phrase after `to`,
  as JF in integration 6; `is equal to` is read).
- + A verb of the vocabulary after `such that`: `there exists $Y\in D$ such that $Y$ represents the partial left adjoint of $F$ at $X$`.
- `If $F(X)\in A$ for every $X\in C$, then …`: JD found it refused. `If $F(X)\in A$ for every $X\in C$, then $F(X)\in A$ for every $X\in C$.` is read with the merged checker, so the
  cause is another part of JD's sentence.

Reader (JE, design 10):

- A condition with two clauses whose subjects are notions: `the first component of $f$ is an epimorphism and the second component of $f$ is an isomorphism`. Each alone is read.
- + An existence claim about an object of a sort: `Then there exist an object $c$ of the augmented simplex category and a morphism $g\colon a\to c$ such that …`. With a letter in `C`,
  `there exist morphisms $g\colon a\to c$ and $h\colon c\to b$ such that $f=h\circ g$` gives `type mismatch`.
- + `Let $F\colon C\to\mathrm{Ho}(C)$ be a functor.` gives `unknown noun: functor` (the signature with a built category, JD in integration 3), and `Let $F$ be the localization functor from $C$ to
  $\mathrm{Ho}(C)$.` gives `unsupported construction`.
- + `initial object` at a closed sort: `$a$ is an initial object` for an object of the augmented simplex category asks for the structure `category`. (R2 of integration 6, for another word.)
- A noun with `and` in it cannot be bound: `objects of the simplex category presented by generators and relations` is cut at `and`.
- + `$f-g$ is homotopic to $0$` (chain maps, or morphisms of complexes): `type mismatch`. `0` is no morphism where an adjective takes one.
- `the cofibrant object $X$` needs `a model category with initial object with terminal object`. The class `model category` has both by definition and should give them.
- A category named with an exponent (`$K^+(C)$`, `$D^+(C)$`): a built category is `\mathrm{NAME}(C)` only.
- Audit: a step reads the hypotheses before it again. The claim of `tests/GapDeviceJE43` costs the sum of its two hypotheses (3.2 and 4.8 GB, the claim 8.4 GB). Their reading, kept from their
  own step, would halve it.

Design (JA, R8 to R11). Of the reader items, the first (its first sentence), the Picard class, EVEN, LIST, the sum of SCAL and the hypothesis left out were tried with the merged checker and confirmed:

- R8. A family of types: `Let $(G_i)_{i\in I}$ be a family of groups` (rings, modules). Free products of families, pushouts, direct limits and products over all primes wait for it (8 rows with
  ten uses or more).
- R9. A sort of the functions that are given for every ring at once, as `class of ring homomorphisms` is for classes: then `$f$ is polynomial in the components of the Witt vectors`
  (`WittVector.IsPoly`). Perhaps vocabulary only; the natural sentence is missing.
- R10. A property of a class of morphisms (`stable under composition`) at the closed categories (schemes, commutative rings). It is read only at a category that the article binds, so `the
  class of morphisms of commutative rings in $P$` has no claim.
- R11. A type that depends on objects of the article (an ideal, a grading, two subgroups, a polynomial): the adic completion, homogeneous localizations, HNN extensions, the tilt (9 rows).

Reader (JA, designs, checkpoint 3):

- A condition of two clauses, where a shorter phrase begins with the same words: `If $P$ is local for standard coverings of the target and $f$ belongs to the class $P$, then …` (`local` is a phrase too; with `$P$ is
  local` it is read). The shorter phrase is taken and the longer one not tried; the same fault makes `If …, then $w$ lies over the infinite place $v$.` unreadable (`tests/GapUnblockJA8` keeps `is lying over the
  infinite place`). The longest phrase should win (the uniform probability mass function of JB in integration 5). JA's other sentence, `If $P$ is stable under composition and $P$ contains the localization maps at
  elements, then …`, is read with the merged checker.
- `Let $c$ be the Picard class of $M$ over $R$.` is `unsupported construction`, where the notion takes its type from the second argument. (R1 of integration 6 for another kind of notion.)
- `Throughout, let $R$ be a commutative ring, let $M$ be an invertible module over $R$ and let $N$ be an invertible module over $R$.` gives `has several meanings` for a later phrase; in two
  sentences with `Throughout` it is read. Compare JC's fault above: the entries seem to be there twice.
- `Let $(N_k)$ be a filtration for $I$.` (a noun of sequences with a complement); `$N$ is a filtration for the ideal $I$`.
- EVEN `Suppose that $n$ is even.` for a natural number in the field `types`.
- LIST `Suppose that $a\ne 0$, $b\ne 0$ and $c\ne 0$.`: a list of formulas with commas. With `and` alone it is read.
- SCAL `$A=cB$` for matrices over a ring `$R$` and `$c\in R$`; `$\sum_{i\in I}c_i$` in a field `$K$` of the article (`an element of $K$ where a number is expected`).
- `Let $P$ be the class of flat ring homomorphisms.` is taken for the binding of a map. `$P$ consists of the flat ring homomorphisms` is read.
- `the determinant of $A$ is invertible`; `Let $A$ be an invertible square matrix over $R$ indexed by $I$.` is read.
- (Reported since 0.15.0.) A hypothesis about a letter that the claim does not name is still left out: `Let $h\in A$. Suppose that $2h=1$. Let $x$ … . Then $xy=yx$.` The claim is stronger than the sentence, so nothing false is
  certified, but it cannot be proved and nothing says why. (The line in the reports that the merge of RD asks for.)
- A check for the vocabulary: a noun with the complement `of $X$` and a notion that begins with the same words. `the ideal class of $I$` was read as `an ideal class of $I$`. The entry has other
  words now; `glossary --bundles` could refuse such a pair, as the complement of integration 5.

Rows with a mark that should be looked at again (from a sample of 130 skips and the rows with the most uses of some groups; the marks are not changed):

- `Turing.*` (JC, skip, some twenty rows: `Turing.TM0.eval`, `Turing.TM0.step`, `Turing.Tape.move`, `Turing.Tape.write`, `Turing.ToPartrec.Code.eval`): the note says `a data structure or a machine of a programming
  language, which articles do not name`. Articles on computability define Turing machines, their tape and their computation. They are stuck, not skipped; the translations between the models (`TM1to1.tr…`) are skips.
- `CategoryTheory.Comma.mapLeftIso` (JD, skip, 18 uses): isomorphic functors give equivalent comma categories. The note is `an isomorphism between two constructions`; it is an equivalence of
  categories, and its dual `Comma.mapRightIso` is marked done.
- `ChainComplex.toSingle₀AsComplex` (JE, skip): the chain complex of a map from a complex to an object in degree zero is what `the augmented chain complex of $K$ and $f$` means. Covered by a phrase, not bookkeeping.
- JD's pattern `…Iso` also took statements about functors with values in sets that articles state and that cannot be read: `colimitHomIsoLimitYoneda` and its variants (Hom takes colimits to
  limits), `colimitYonedaHomIsoLimit…` (the Ind-Yoneda lemma), `limitCompYonedaIsoCocone`. JD's own rule for functors to `Type` makes them stuck. `Functor.FullyFaithful.homMulEquiv` and
  `yonedaMonObjIsoOfRepresentableBy` are decided by their head too, and say more than the note.
- `NumberField.Units.logEmbedding`, `NumberField.Units.unitLattice` (JA, skip): the logarithmic embedding of the units and its lattice are in every account of Dirichlet's unit theorem. That Mathlib leaves
  out a place of its choice makes them stuck (the place as an argument), not skipped. `ValuationSubring.valuation` (JA, skip) is the valuation of a valuation ring, which articles name; its value group
  is what is missing.

A note on the ledger: most of the marks skip and stuck are on rows that are still blocked by their types (`mathlib_gap.py` keeps the mark only of a row in the ledger), so they have no effect and the number
of blocked rows does not show them. After integration 7 these are 4739 of the 16182 blocked rows (2821 skip, 1881 stuck, 37 done). A column for the mark in `.mathlib-gap/blocked.tsv` would show how much is left to decide.

Wording that no author uses (third checkpoints of JA, JC, JD, JE): `$x$ forms with $y$ the fundamental solution of the Pell equation with parameter $d$`, `the value of the dual number $x$ at $e$`, `the max-plus element of $a$`, `the image of $m$ in the symmetric
algebra over $R$`, `the skew variable over $R$`, `the two-torsion polynomial of $W$`, `the image of the free magma element $u$ under $g$`, `Let $u$ be an element of the free nonassociative algebra …` with its type repeated in every phrase (JA); `$x$ is sent by $f$ to $y$` (an author writes `$f$ sends $x$ to $y$` or `$f(x)=y$`), `$x$ is joined by an arrow of $D$ to $y$`, `code for partial recursive
functions`, `constant code of $n$`, `the approximation of $f$ at the stage $n$`, `the one-point partial bijection from $x$ to $y$`, `the covering function of $X$ over $R$`, `the value of the incidence function $f$ at $x$
and $y$` (`$f(x,y)$`), `the value of the extension of $f$ to the Dedekind cuts at $c$`, `the system obtained from $\mathcal{C}$ by removing the empty set`, `$a$ is below $b$ in the antisymmetrization` (JC); `$M$ is induced by an
adjunction of $F$ with $G$` (`by the adjunction $F\dashv G$`), `$\alpha$ is induced by the adjoint triple $F$ and $G$ and $H$` (commas, or `$F\dashv G\dashv H$`), `the isomorphism class of $X$ in $\mathrm{Sk}(C)$`, `isomorphic as an object to`
(JD); `the canonical morphism of $E$ from $f$ to the composite with $g$ in degree $n$`, `a model category with initial object with terminal object`, `the first inclusion into the ordinal sum of $a$ and $b$`, `the coface
generator from dimension $n$ with index $i$`, `the normalized summand inclusion at $x$ with coefficients in $R$`, `a composite of codegeneracy generators`, `equal as a morphism to` (JE). `exhibits … as the comma category of $F$ and $G$`,
`$F$ is left adjoint to $G$`, `proper coloring`, `hypergraph`, `cylinder object`, `split simplicial object` and `left-homotopic` are as authors write them.


# Named categories and categories built from several arguments (0.14.0, agent RD)

What reads now: `docs/writing.md`, `tests/ConcreteCategories`, `tests/NamedCategories`, `tests/CommaCategories`, `tests/JoinCategories`. What is left open:

- A natural transformation between two functors that start at a named category: `$a(X)$` and `$a=b$` are read, a word about it as a morphism
  (`$a$ is an isomorphism`) is refused. These natural transformations are in `Type 1`, and `SmallCategory` has its morphisms in `Type`: it needs a second universe.
  From a category of the article to a named one it is read.
- `TypesModel.lean` still has definitions about one category that take it in `Type` only. A claim that says one of them of a named category is read, but
  its Lean statement cannot be written, and the build stops with a message. Of 115 claims of existing articles with one end of the functor replaced
  by the category of abelian groups, one did this (`the augmentation point` of an augmented simplicial object, `JEAugPointOf`).
- Counted at the merge: about 500 of the definitions of the last batches (JE 274, JD 223, JB 16, JF 13) and 240 older ones take a category in
  `Type` only (`.{0,0}`). They need a universe for the objects to be said of a named category.
- `We write $\mathbf{Top}$ for the category of topological spaces.` gives a symbol for the set of the objects (`$X\in\mathbf{Top}$`). The symbol is
  refused at an end of a functor (`$F\colon C\to\mathbf{Top}$`, the warning says `unknown noun: functor`).
- `Let $F$ be the forgetful functor from … to ….` is not read: the sentence has to say something of the functor. The same for `Let $P$ be the first
  projection of $\mathrm{Comma}(F,G)$.`
- `$F\downarrow G$` and `$X\downarrow F$` are not read for the comma category: write `\mathrm{Comma}(F,G)`, `\mathrm{StructuredArrow}(X,F)`.
- `$\mathrm{StructuredArrow}(X,F)^{\mathrm{op}}$`, and `\mathrm{Comma}(F,G)` of functors to a named category, are refused.
- `\mathrm{Rep}_K(G)` and `\mathrm{Act}(G,C)` are in `Type 1` and are built from a group and a field (a category): they need a named category with two
  arguments (`Elab.categoryName` has one letter). The reading of the arguments is there (`Elab.builtArgs`).


# Integration 8: checkpoint 4 of JA (reader 0.15.0)

Reader (JA; R12 of its designs, and what it met while writing the articles; its `designs.md` has more):
- A family of objects of a sort: `Let $(x_i)_{i\in I}$ be a summable family of Hahn series over $R$.` A noun binds one object of a sort, and `family of` is read as `set of`.
- The condition that makes a phrase meaningful is not found in a later `Suppose`: `Let $p,q\in S$. Let $c$ be the incenter of the simplex with vertex set $S$. Suppose that $p\ne q$.` Give it where you bind
  (`let $p,q\in S$ with $p\ne q$`).
- A phrase of a field cannot contain a formula that names no object of the article: `root system of type $G_2$`.
- One phrase after two subjects (tried at the integration, refused): `Then $\alpha$ or $-\alpha$ is positive with respect to the system $\Delta$ of simple roots of $\Phi$.` (`type mismatch`), `Then either $\alpha$ or $-\alpha$ is …`.
- One phrase for several objects (refused): `Let $a$, $b$ and $c$ be the heights of $\alpha$, $\beta$ and $\alpha+\beta$ with respect to ….` So `tests/GapUnblockJA58` says the whole phrase three times.
- `Let $(A_n)$ be a nonnegative grading of $R$.` does not define the letter `$A$` (`A is not defined`); `tests/GapUnblockJA64` writes `Let $(A_n)$ be a sequence of subsets of $R$. Suppose that $A$ is a nonnegative grading of $R$.`
- `Suppose that $\chi(a)\notin\{0,1\}$ for some integer $a$.` with complex values is a type mismatch.

Decisions of JA that were not taken over (the rows stay undecided):
- skip of `LieDerivation.ad`: `every derivation of $L$ is inner` is a theorem that articles state (Mathlib `LieDerivation.IsKilling.range_ad_eq_top`), and no phrase says `inner derivation`.
- skip of `Orientation.map`: an article says that a linear map preserves the orientation, and that this holds exactly where the determinant is positive (Mathlib `Orientation.map_eq_iff_det_pos`).
- stuck of `LieModule.Weight.IsNonZero`, `IsZero`, `toLinear`, `LieModule.chainTopCoeff`, `chainBotCoeff`, `chainTop`: the note says that a weight is a form on a subalgebra of the article. Here it is a function on the nilpotent Lie algebra `L` itself, a type that a
  sentence binds. (For `LieSubalgebra.root` and `LieAlgebra.IsKilling.…` the note is right.)
- stuck of `ContRepresentation.restrict`, `invariants`, `coind₁`: the note says `an object of a category`. `ContRepresentation` is a homomorphism of a group into the continuous linear maps, no category is in it.
- stuck of 16 rows of `Algebra.Generators`, `Algebra.Presentation`, `Algebra.PreSubmersivePresentation`, `Algebra.SubmersivePresentation`: the note says that the types of the variables and relations are inside. They are parameters there: generators are a
  family `I → S` with a section, a presentation has a family of polynomials too. For `Algebra.Extension` and `Module.Relations` the note is right.
- done of `Orientation.volumeForm`: JA's area form is the one of a plane, Mathlib's has `n` vectors of an oriented space of dimension `n`. Now stuck.
- Doubtful, kept as stuck: `RootPairing.CorootForm`, `coreflection`, `corootSpan` (the note says that the dual space is no type of the article, but the coroots and the dual root system are read as linear forms on `V`).

Wording that is stiff: `the height of $\alpha$ with respect to the system $\Delta$ of simple roots of $\Phi$` (an author writes `the height of $\alpha$` once `$\Delta$` is fixed), `the element obtained from the dual number $x$ by substituting $e$ for the dual unit`,
`the conductor of the Dirichlet character $\chi$ modulo $N$` (`the conductor of $\chi$`), `Suppose that $f$ is compatible with the divided powers $\gamma$ on $I$ and $\delta$ on $J$`. A phrase has to repeat every object that its meaning needs: the reader could
take them from the sentence that binds the letter.

# Integration 8, second part: checkpoint 4 of JB (reader 0.15.0)

Reader (met in `tests/GapUnblockJB30` to `JB38`; each sentence was tried at the integration and is refused; R18 and design 34 are in JB's `designs.md`):
- A noun that takes two objects binds one letter: `Let $p$ and $q$ be formal multilinear series on $E$ with values in $F$.`, `Let $s$ and $t$ be sections of the structure sheaf of $X$ over $U$.` The articles say the sentence twice.
- One phrase after two subjects, for a modifier with an object: `If $\omega$ and $\psi$ are integrable along the path $\gamma$, …`.
- A word may not be left out where the letter says it: `integrable along $\gamma$`, `the reverse of $\gamma$`, `Riemann-integrable over $B$`, `the concatenation of $\gamma$ and $\delta$`. (Written: `along the path $\gamma$`, `over the box $B$`.)
- `Let $\gamma$ be a path from $x$ to $y$.`: `path` is not read as a noun with these two points. Written: `Let $\gamma$ be a path in $X$ with $\gamma(0)=x$ and $\gamma(1)=y$.`
- `Let $f\colon\mathbb{R}^I\to\mathbb{R}$ be a map.` with an index set `$I$` (`type mismatch`). Written, and stiff: `Let $f$ be a real function of real vectors over $I$.`
- `the constant path at $\gamma(0)$`: a phrase takes a letter there, so `tests/GapUnblockJB32` introduces `$x$`, `$\delta$`, `$\eta$` and `$c$` for one sentence.
- `Let $\mu$ be the measure induced by the content $m$.` (`unsupported construction`). Written: `Let $\mu$ be a measure on $X$. If $\mu$ equals the measure induced by …`.
- `Let $x\in X$.` for a locally ringed space `$X$`. Written: `Let $x$ be a point of $X$.`
- The fiber product of two continuous maps of profinite spaces that are bound as types is not read, only the one of two morphisms of the category.

Decisions of JB that are doubtful and were kept:
- skip of `ordinaryHypergeometricSeries` and `schwartzSeminormFamily`: an article can name both. The terms of the series and the seminorms are read as formulas.
- stuck of `kuratowskiEmbedding`: the note speaks of the space `ℓ^p` of a family. Here it is the space of the bounded real sequences, and that is the only thing to build.

Less general than Mathlib, as documented: curve integrals and power series over the real numbers, box integrals of real functions.

Wording that is stiff: `the embedding of the topological pair of the embedding $f$`, `real function of real vectors over $I$`, `the partition of $B$ into its half-size parts`.

# Integration 9: checkpoint 4 of JF (reader 0.15.0)

Reader (each sentence was tried at the integration and is refused; JF's `designs.md` 15 to 18 have more):
- A sort of things on an object is not read at an object of a named category: `Let $X$ be a scheme. Let $E$ be a sink on $X$.` (`unknown noun: sink on`). So the covers of a scheme are no sinks, and `QuasiCompactCover` has no subject.
- A named category has no short complexes: `Let $R$ be a ring. Let $S$ be a short complex in the category of modules over $R$.` (`"short complex" needs the structure category on $R$`).
- A functor between named categories cannot be named by a noun phrase: `Let $G$ be the forgetful functor from the category of groups to the category of sets.` (`unknown noun`). The articles write `Let $G$ be a functor from … to …. If $G$ is the
  forgetful functor from … to …, then …`. `The free functor … is left adjoint to the forgetful functor …` without the letter `$G$` is refused too.
- `Let $f\colon Y\to X$ be a morphism of $C$.` with objects that no sentence binds before; `Let $g\colon X\to Y$ be a morphism of the category of modules over $R$.`
- A phrase with two objects inside another or after `contained in`: `the restriction of the pullback of $s$ along $f$ to $V$`, `… is contained in the pullback of $T$ along $f$`. It gets a letter in the articles. (With one object it is read: `the closed subscheme defined by the radical of $I$`.)
- `Let $S$ be the maximal sieve on $X$.` (`type mismatch`), `Let $J$ be the radical of $I$.` (`unsupported construction`): a phrase whose value is of a sort defines no letter. So the articles write `Let $S$ be a sieve on $X$. If $S$ is the maximal sieve on $X$, then …`, and many sentences begin with such an `If`.
- `$U\cap V$` of open subschemes (`type mismatch`), `the inclusion of $U$` (written: `the inclusion morphism of $U$`).
- `$f^*S$` for the pullback of a sieve; `Let $S$ be a closed sieve on $X$ for $J$.` (written: `$S$ is closed for $J$`).
- `If $M$ is isomorphic to $N$` for sheaves of modules on a scheme (written: `isomorphic as a sheaf of modules to`), since the sort has no morphisms (design 16).

Read, though the articles do not use it: `Let $f\colon X\to Y$ be a quasi-compact morphism. Let $U$ be a quasi-compact open subscheme of $Y$.`, `Let $C$ be a category with pullbacks.`, `Let $M$ be a quasi-coherent sheaf of modules on $X$.`

Decisions of JF that were not taken over (the rows stay undecided), 31 stuck rows:
- 19 rows about sheafed spaces, 8 about sieves, presieves, a point and the coborder, and `GrothendieckTopology.Point.map`: the notes say themselves that an entry is possible now and was not written, or that nothing was decided.
- `PreZeroHypercover.pullbackCoverOfLeft`, `pullbackCoverOfRight`, `sigmaOfIsColimit`: the note speaks of the covers of a scheme. They are about sinks on an object of any category, which JF reads.
- Doubtful, kept: `Sheaf.Ω` (one presheaf of sets, no category of sheaves is needed to say it).

Wording that is stiff: `the sieve on $X$ generated by the objects $Y$`, `the complement of the support of $I$`, `the module of pairs of $X$ and $Y$` (`the product of`), `is isomorphic as an object to`, `the extension of scalars along $f$` only as `the functor of extension of scalars along $f$`.
`tests/GapSortJF56` binds `$V$` and `$W$` in two lemmas that do not use them.

Audit: a sentence that names two categories costs 6 to 8 GB (`tests/GapSortJF48` to `50`, `53`, `59`, `60`, `65` to `67`, `70`, `71`, `73`); JF's design 18 has the cause so far.

# Integration 9, second part: checkpoint 4 of JE (reader 0.15.0)

Reader (each sentence was tried at the integration and is refused):
- `Let $F\colon C\to D$ be an exact functor.` and `Suppose that $F$ is exact.` between abelian categories. Written, and stiff: `$F$ is exact between abelian categories`.
- `Let $s$ be an edge of $X$.`, `Let $x$ be a vertex of $X$.`, `the $n$-skeleton of $X$` (written: `the skeleton of $X$ of dimension $n$`), `Let $x$ be a simplex of $A$.` for a simplicial subset `$A$`.
- `$A\cup B$`, `$A\cap B$` and `$A\subseteq B$` of simplicial subsets (`type mismatch`). Written: `the union of $A$ and $B$`, `is contained in`.
- `Then $A$ is contained in the union of $A$ and $B$.`, `… in the skeleton of $X$ of dimension $n$`: a phrase with two objects after `contained in`. Such a phrase gets a letter (`If $D$ is the intersection of $A$ and $B$, …`). As the subject it is read.
- `Let $z$ be a cochain from $K$ to $L$ of degree $n$.` without `in $C$`, `If $z$ is a cocycle, …`. Written: `a cochain in $C$ from $K$ to $L$ of degree $n$`, `a cocycle in $C$`: the complexes know their category.
- `Let $a$ and $b$ be extension classes in $C$ of $X$ by $Y$.`: a noun with several objects binds one letter, as in JF and JB.
- `the total complex of $K$ is isomorphic to the total complex of $L$`. Written with letters for both.
- `the composite of $u$ and then $v$` is the order of Mathlib; an author writes `$v\circ u$` or `$v\cdot u$`.

Corrected at the integration: `the vertex of $s$ with index $i$` took any number `$i$` and counted modulo the number of vertices. It asks for `$i$` at most the dimension of `$s$` now.

Decisions of JE that were not taken over (the rows stay undecided):
- 53 rows that the notes call `next candidates`: nothing stands against an entry, it was not written.
- Rows whose note does not meet the definition: `Ext.hom'`, three `opEquiv`, `prodStdSimplex₁.filtration`, `intersectionNondeg`, `SSet.Edge.CompStruct.map`, `skeletonOfMono` and others (the list is in the report of the integration).
- 6 rows about functors to `$\mathrm{K}(D)$` and their natural transformations: such a functor is read, only the phrase is missing. (For triangles in `$\mathrm{K}(C)$` and groups of morphisms the note is right.)
- skip of `CochainComplex.mappingCone.trianglehRotateIsoTrianglehOfDegreewiseSplit`: the isomorphism of triangles is a statement that an article makes.

Wording that is stiff: `Suppose further that …` several times in one lemma, `Let $S\subseteq\mathbb{R}$.` for a set of vertices of a standard simplex (`tests/GapDeviceJE45`), `$F$ is invertible after localization at $W$ and $V$`.
