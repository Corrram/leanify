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

