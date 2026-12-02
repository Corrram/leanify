import TypeSubs.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel
import Leanify.Denote

/-! # The claims of `article.tex` as the translator states them

`#leanify_statements` writes every claim of the article as a Lean statement
(`Leanify.Translate`). Each is compared here with the statement written by hand: the two are
the same by definition (`rfl`), so the kernel checks every comparison. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements TypeSubs "article.tex"

namespace TypeSubs.Stated
open Leanify.Types

/-! ## Subgroups: a variable for a subgroup is a `Subgroup` of Mathlib, and a normal subgroup
of the whole group is one with `Subgroup.Normal`; a set that is not a variable, or that is
normal in a subgroup, is said to be one by the vocabulary's constants -/

example : claim0 = (∀ (G : Type) [CommGroup G] (H : Subgroup G), IsNormalIn Set.univ (H : Set G)) := rfl
example : claim1 = (∀ (G : Type) [Group G] (H K : Subgroup G), IsSubgroup ((H : Set G) ∩ K)) := rfl
example : claim2 = (∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal], IsSubgroup (N : Set G)) := rfl
example : claim3 = (∀ (G : Type) [Group G] (H N : Subgroup G) [N.Normal],
    IsNormalIn (H : Set G) ((H : Set G) ∩ N)) := rfl
example : claim4 = (∀ (G : Type) [Group G] (H : Subgroup G), (1 : G) ∈ H) := rfl
example : claim5 = (∀ (G : Type) [Group G] (H : Subgroup G), ∀ g ∈ H, g⁻¹ ∈ H) := rfl
example : claim6 = (∀ (G : Type) [Group G], IsNormalIn Set.univ (centerOf (Set.univ : Set G))) := rfl
example : claim7 = (∀ (G : Type) [Group G], IsSubgroup (centerOf (Set.univ : Set G))) := rfl
example : claim8 = (∀ (G : Type) [Group G] (S : Set G), IsSubgroup (generatedBy S)) := rfl

/-! ## Orders and indices: numbers, `0` where they are infinite, as in Mathlib -/

example : claim9 = (∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    cardOf (Set.univ : Set G) = indexIn Set.univ (H : Set G) * cardOf (H : Set G)) := rfl
example : claim10 = (∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), (H : Set G).Finite) := rfl
example : claim11 = (∀ (G : Type) [Group G] [Finite G] (g : G),
    Leanify.Prelude.isInt (orderOfElt g) ∧ Leanify.Prelude.isInt (cardOf (Set.univ : Set G)) ∧
      ∃ k : ℝ, Leanify.Prelude.isInt k ∧ cardOf (Set.univ : Set G) = orderOfElt g * k) := rfl
example : claim12 = (∀ (n : ℝ), Leanify.Prelude.isInt n ∧ 0 < n → ∀ (G : Type) [Group G],
    cardOf (Set.univ : Set G) = n → ∀ (g : G), g ^ ⌊n⌋₊ = 1) := rfl
example : claim13 = (∀ (G : Type) [Group G] (H : Subgroup G), indexIn Set.univ (H : Set G) = 2 →
    IsNormalIn Set.univ (H : Set G)) := rfl
example : claim14 = (∀ (G : Type) [Group G] (g : G), orderOfElt g = 2 → g = g⁻¹) := rfl
example : claim15 = (∀ (G : Type) [Group G] [IsCyclic G] (H : Subgroup G), IsCyclicSet (H : Set G)) := rfl

/-! ## Elements and maps -/

example : claim16 = (∀ (G : Type) [Group G], (¬∀ (a b : G), a * b = b * a) → ∃ a b : G, ¬a * b = b * a) := rfl
example : claim17 = (∀ (G : Type) [Group G] (g h : G), g * h * g⁻¹ * h⁻¹ = 1 ↔ g * h = h * g) := rfl
example : claim18 = (∀ (G : Type) [Group G] (H : Type) [Group H] (φ : G → H), IsGroupHom φ →
    IsNormalIn Set.univ (kerOf φ)) := rfl
example : claim19 = (∀ (G : Type) [Group G] (H : Type) [Group H] (φ : G → H), IsGroupHom φ →
    IsSubgroup (Set.range φ)) := rfl

/-! ## Ideals, subrings and units: an ideal of a subring is an ideal of that subring -/

example : claim20 = (∀ (R : Type) [CommRing R] (I : Ideal R) [I.IsPrime], IsIdealOf Set.univ (I : Set R)) := rfl
example : claim21 = (∀ (R : Type) [CommRing R] (M : Ideal R) [M.IsMaximal],
    IsPrimeIdealOf Set.univ (M : Set R)) := rfl
example : claim22 = (∀ (R : Type) [CommRing R] (I J : Ideal R), IsIdealOf Set.univ ((I : Set R) ∩ J)) := rfl
example : claim23 = (∀ (R : Type) [Ring R] (S : Subring R) (I : Set R), IsIdealOf Set.univ I →
    IsIdealOf (S : Set R) (I ∩ S)) := rfl
example : claim24 = (∀ (R : Type) [CommRing R] (S : Type) [CommRing S] (f : R → S), IsRingHom f →
    IsIdealOf Set.univ (kerZero f)) := rfl
example : claim25 = (∀ (R : Type) [Ring R] (S : Subring R), (1 : R) ∈ S) := rfl
example : claim26 = (∀ (K : Type) [Field K] (x : K), ¬x = 0 → IsUnit x) := rfl
example : claim27 = (∀ (K : Type) [Field K] (x : K), ¬x = 0 → IsUnitIn Set.univ x) := rfl
example : claim28 = (∀ (R : Type) [CommRing R] (u : R), IsUnitIn Set.univ u → ∀ (v : R), IsUnitIn Set.univ v →
    IsUnitIn Set.univ (u * v)) := rfl
example : claim29 = (∀ (R : Type) [CommRing R] (x : R), IsNilpotent x → IsUnit (1 + x)) := rfl
example : claim30 = (∀ (R : Type) [Ring R] (e : R), e * e = e → (1 - e) * (1 - e) = 1 - e) := rfl

/-! ## What is said of a type is said of its structure (`$G$ is infinite`: the class), and the
same words of a subset of the set (`a finite subgroup`) -/

example : claim31 = (∀ (G : Type) [Group G] (H : Subgroup G), (H : Set G).Finite → ∀ [Infinite G],
    IsSubgroup (H : Set G) ∧ ¬∀ g : G, g ∈ H) := rfl

/-! ## A noun of types inside a noun phrase (`of a commutative ring`) is one more type; the words
about ideals, the characteristic and the number of elements -/

example : claim32 = (∀ (R : Type) [CommRing R] (M : Ideal R) [M.IsMaximal],
    IsPrimeIdealOf Set.univ (M : Set R)) := rfl
example : claim33 = (∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] (P : Ideal R) [P.IsPrime],
    (∃ x ∈ P, ¬x = 0) → IsMaximalIdealOf Set.univ (P : Set R)) := rfl
example : claim34 = (∀ (G : Type) [Group G] (H : Subgroup G), IsSubgroup (H : Set G) → (∀ g ∈ H, g = 1) →
    IsNormalIn Set.univ (H : Set G)) := rfl
example : claim35 = (∀ (p : ℝ), Leanify.Prelude.isInt p ∧ 0 < p → ∀ (K : Type) [Field K], charOf K = p →
    charOn (Set.univ : Set K) = p) := rfl
example : claim36 = (∀ (G : Type) [Group G], 0 < cardOf (Set.univ : Set G) →
    Leanify.Prelude.isInt (cardOf (Set.univ : Set G)) → 2 ≤ cardOf (Set.univ : Set G) →
    (∀ (a b : ℝ), (Leanify.Prelude.isNat a ∧ Leanify.Prelude.isNat b) ∧ a * b = cardOf (Set.univ : Set G) →
      a = 1 ∨ b = 1) → IsCyclic G) := rfl
example : claim37 = (∀ (G : Type) [Group G] (g : G), 0 < orderOfElt g ∧ orderOfElt g ≤ 2 → g ^ 2 = 1) := rfl

/-! ## Sums and products of subsets -/

example : claim38 = (∀ (R : Type) [CommRing R] (I J : Ideal R),
    IsIdealOf Set.univ (setAdd (I : Set R) J)) := rfl
example : claim39 = (∀ (G : Type) [Group G] (H N : Subgroup G) [N.Normal],
    IsSubgroup (setMul (H : Set G) N)) := rfl

/-! ## Sets and maps -/

example : claim40 = (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (S : Set H),
    IsOrthonormalSet S → ∀ (x y : H), (x ∈ S ∧ y ∈ S) ∧ ¬x = y → inner ℝ x y = 0) := rfl
example : claim41 = (∀ (X : Type) [MetricSpace X] (Y : Type) [MetricSpace Y] (f : X → Y),
    IsLipschitz f → UniformContinuous f) := rfl
example : claim42 = (∀ (X : Type) [MetricSpace X] (f : X → X), IsContraction f → Continuous f) := rfl
example : claim43 = (∀ (X : Type) [MetricSpace X] (Y : Type) [MetricSpace Y] (f : X → Y),
    Isometry f → Function.Injective f) := rfl
example : claim44 = (∀ (G : Type) [Group G] (φ : G → G), IsGroupHom φ ∧ Function.Bijective φ → φ 1 = 1) := rfl

/-! ## A vector space whose field is not named: over every field -/

example : claim45 = (∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] (U : Set V),
    IsSubspace K U → ∀ (W : Set V), IsSubspace K W → IsSubspace K (U ∩ W)) := rfl
example : claim46 = (∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] [Module.Finite K V]
    (W : Set V), IsSubspace K W → (0 : V) ∈ W) := rfl

/-! ## Quotients: `$G/N$` is Mathlib's `G ⧸ N`, and `$R/I$` is `R ⧸ I` -/

example : claim47 = (∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal],
    (∀ a b : G ⧸ N, a * b = b * a) ↔ ∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ N) := rfl
example : claim48 = (∀ (R : Type) [CommRing R] (I : Ideal R),
    IsDomain (R ⧸ I) ↔ IsPrimeIdealOf Set.univ (I : Set R)) := rfl
example : claim49 = (∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal],
    cardOf (Set.univ : Set (G ⧸ N)) = indexIn Set.univ (N : Set G)) := rfl
example : claim50 = (∀ (G : Type) [CommGroup G] (H : Subgroup G) [H.Normal] (a b : G ⧸ H), a * b = b * a) := rfl
example : claim51 = (∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal] (H : Subgroup (G ⧸ N)),
    (1 : G ⧸ N) ∈ H) := rfl
example : claim52 = (∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal] [IsCyclic G], IsCyclic (G ⧸ N)) := rfl

/-! ## A ring that is a field -/

example : claim53 = (∀ (R : Type) [CommRing R] (I : Ideal R),
    IsAField (R ⧸ I) ↔ IsMaximalIdealOf Set.univ (I : Set R)) := rfl
example : claim54 = (∀ (R : Type) [CommRing R] [IsAField R], IsDomain R) := rfl

/-! ## Separation axioms by their letters, and the closure as a bar -/

example : claim55 = (∀ (X : Type) [TopologicalSpace X] [T1Space X] (x : X), IsClosed ({x} : Set X)) := rfl
example : claim56 = (∀ (X : Type) [TopologicalSpace X] [T1Space X], T0Space X) := rfl
example : claim57 = (∀ (X : Type) [TopologicalSpace X] (x : X), x ∈ closure ({x} : Set X)) := rfl

/-! ## A set as a domain: a map on a subset is a map of the subtype, and an element bound in the
subset is an element of it; `↑a` is the object that it is -/

example : claim58 = (∀ (X Y : Type) (A : Set X) (f : ↥A → Y), Function.Injective f →
    ∀ a b : ↥A, f a = f b → (a : X) = b) := rfl
example : claim59 = (∀ (G : Type) [Group G] (H : Subgroup G) (f : ↥H → ↥H) (h : ↥H), ((f h : ↥H) : G) ∈ H) := rfl
example : claim60 = (∀ (X : Type) [TopologicalSpace X] (K : Set X), IsCompact K →
    ∀ (f : ↥K → ↥K) (x : ↥K), ((f (f x) : ↥K) : X) ∈ K) := rfl
example : claim61 = (∀ (X Y : Type) (B : Set Y) (g : X → ↥B), Function.Surjective g →
    ∀ b : ↥B, ∃ x, ((g x : ↥B) : Y) = b) := rfl
example : claim62 = (∀ (G : Type) [Group G] (H : Subgroup G) (f : ↥H → ↥H), Function.Bijective f →
    ∀ h : ↥H, ∃ k, ((f k : ↥H) : G) = h) := rfl
-- (an element that is bound in the set before the map: the domain is bound where the set is)
example : claim63 = (∀ (X : Type) (A : Set X) (a : ↥A) (f : ↥A → ↥A), ((f a : ↥A) : X) ∈ A) := rfl

/-! A definition about a map on a subset: a Lean definition for every type with an inclusion
into `X` that is the domain of some set and has its distances from `X` (the inclusion is an
isometry), used at the subtype -/

example : @shrinking = fun (X : Type) [MetricSpace X] {S : Type} [Incl X S] [MetricSpace S] (f : S → S) =>
    ∃ A : Set X, (IsDomainOf (inclOf : S → X) A ∧ Isometry (inclOf : S → X)) ∧
      ∀ a b : S, Dist.dist (inclOf (f a) : X) (inclOf (f b)) ≤ Dist.dist (inclOf a : X) (inclOf b) := rfl
example : claim64 = (∀ (X : Type) [MetricSpace X] (A : Set X) (f : ↥A → ↥A), shrinking X f →
    ∀ a b : ↥A, Dist.dist ((f (f a) : ↥A) : X) (f (f b)) ≤ Dist.dist (a : X) b) := rfl

/-! A set of sets as a domain, and a set with a Greek name: an element of the domain of a set
of sets is the set that it is (`↑B`) -/

example : claim65 = (∀ (X : Type) (𝒜 : Set (Set X)) (f : ↥𝒜 → X), Function.Injective f →
    ∀ B C : ↥𝒜, f B = f C → ∀ x : X, x ∈ (B : Set X) ↔ x ∈ (C : Set X)) := rfl
example : claim66 = (∀ (X : Type) (𝒜 : Set (Set X)) (f : ↥𝒜 → X) (B : ↥𝒜),
    (∀ C : ↥𝒜, f C ∈ (C : Set X)) → ∃ x, x ∈ (B : Set X)) := rfl
example : claim67 = (∀ (X : Type) (Ω : Set X) (u : ↥Ω → ℝ), (∀ x : ↥Ω, 0 ≤ u x) →
    ∀ x : ↥Ω, 0 < u x + 1) := rfl

/-! A set that a formula of the result names, as a domain: the subtype of the set that the
definition gives for the variables of the result -/

example : @S = fun (X : Type) (f : X → X) (x : X) => f x = x := rfl
example : @B = fun (X : Type) [MetricSpace X] (p : X) (r : ℝ) (x : X) => Dist.dist x p < r := rfl
example : claim68 = (∀ (X : Type) (f : X → X) (g : Set.Elem (S f) → Set.Elem (S f)) (s : Set.Elem (S f)),
    f (g s : X) = (g s : X)) := rfl
example : claim69 = (∀ (X : Type) [MetricSpace X] (p : X) (r : ℝ), 0 < r →
    ∀ (f : Set.Elem (B p r) → Set.Elem (B p r)) (x : Set.Elem (B p r)), Dist.dist (f x : X) p < r) := rfl

/-! A subset of the set: its elements are the elements of the domain that are in it, and its
image under the map is the image of these -/

example : claim70 = (∀ (X : Type) (A : Set X) (f : ↥A → ↥A) (C : Set X), (∀ x ∈ C, x ∈ A) →
    ∀ c : ↥A, (c : X) ∈ C → ((f c : ↥A) : X) ∈ A) := rfl
example : claim71 = (∀ (X : Type) (A : Set X) (f : ↥A → X), Function.Injective f →
    ∀ C : Set X, (∀ x ∈ C, x ∈ A) → ∀ D : Set X, (∀ x ∈ D, x ∈ A) →
    (∀ y ∈ f '' {a : ↥A | (a : X) ∈ C}, y ∈ f '' {a : ↥A | (a : X) ∈ D}) → ∀ x ∈ C, x ∈ D) := rfl
example : claim72 = (∀ (X : Type) (A : Set X) (f : ↥A → ↥A) (C : Set X), (∀ x ∈ C, x ∈ A) →
    ∀ x ∈ Subtype.val '' (f '' {a : ↥A | (a : X) ∈ C}), x ∈ A) := rfl

/-! ## The quotient by an equivalence relation: a variable for an equivalence relation is a
`Setoid`, `$X/{\sim}$` is Lean's `Quotient`, and `$[x]$` is `Quotient.mk` -/

example : claim73 = (∀ (X : Type) (s : Setoid X) (x y : X), s.r x y → s.r y x) := rfl
-- (a relation that is not bound as an equivalence relation: a relation)
example : claim74 = (∀ (X : Type) (R : X → X → Prop),
    ((∀ x, R x x) ∧ (∀ x y, R x y → R y x) ∧ ∀ x y z, R x y → R y z → R x z) → Equivalence R) := rfl
example : claim75 = (∀ (X : Type) (s : Setoid X) (x y : X),
    Quotient.mk s x = Quotient.mk s y ↔ s.r x y) := rfl
example : claim76 = (∀ (X : Type) (s : Setoid X) (q : Quotient s), ∃ x, Quotient.mk s x = q) := rfl
example : claim77 = (∀ (X Y : Type) (s : Setoid X) (f : X → Y) (g : Quotient s → Y),
    (∀ x, g (Quotient.mk s x) = f x) → ∀ x y : X, s.r x y → f x = f y) := rfl
example : claim78 = (∀ (X : Type) (s : Setoid X) (g : Quotient s → Quotient s) (x : X),
    ∃ y, g (Quotient.mk s x) = Quotient.mk s y) := rfl

/-! A relation that the article defines as an object: a Lean definition. The quotient by it
takes the proof that it is an equivalence relation, `Quotient ⟨r, h⟩` -/

example : @sim = fun (X Y : Type) (f : X → Y) (x y : X) => f x = f y := rfl
example : claim79 = (∀ (X Y : Type) (f : X → Y), Equivalence (sim f)) := rfl
example : claim80 = (∀ (X Y : Type) (f : X → Y) (h : Equivalence (sim4 f)) (x y : X),
    Quotient.mk ⟨sim4 f, h⟩ x = Quotient.mk ⟨sim4 f, h⟩ y ↔ f x = f y) := rfl

/-! A map that is defined by a property: the claim that there is such a map, and then every
such map -/

example : claim81 = (∀ (X Y : Type) (f : X → Y) (h : Equivalence (sim5 f)),
    ∃ g : Quotient ⟨sim5 f, h⟩ → Y, ∀ x, g (Quotient.mk _ x) = f x) := rfl
example : claim82 = (∀ (X Y : Type) (f : X → Y) (h : Equivalence (sim5 f)) (g : Quotient ⟨sim5 f, h⟩ → Y),
    (∀ x, g (Quotient.mk _ x) = f x) → Function.Injective g) := rfl
example : claim83 = (∀ (X Y : Type) (s : Setoid X) (f : X → Y), (∀ x y : X, s.r x y → f x = f y) →
    ∃ g : Quotient s → Y, ∀ x, g (Quotient.mk s x) = f x) := rfl
example : claim84 = (∀ (X Y : Type) (s : Setoid X) (f : X → Y) (g : Quotient s → Y),
    (∀ x, g (Quotient.mk s x) = f x) → ∀ q : Quotient s, (∀ x y : X, s.r x y → f x = f y) → ∃ x, g q = f x) := rfl

/-! ## The product of two types: `$X\times Y$` is Lean's `X × Y`, the components `$p_1$`,
`$p_2$` are `p.1`, `p.2`, and `$(x,y)$` is the pair -/

example : claim85 = (∀ (X Y : Type) (p : X × Y), (p.1, p.2) = p) := rfl
example : claim86 = (∀ (X Y : Type) (x : X) (y : Y), ∃ p : X × Y, p.1 = x ∧ p.2 = y) := rfl
-- (a map on a product is a map of that type; its two arguments are a pair)
example : claim87 = (∀ (X Y Z : Type) (f : X × Y → Z), Function.Injective f →
    ∀ (x u : X) (y v : Y), f (x, y) = f (u, v) → x = u) := rfl
example : claim88 = (∀ (X Y : Type) (g : X → X × Y) (x : X), ∃ y : Y, (g x).2 = y) := rfl
example : claim89 = (∀ (G : Type) [Group G] (H : Type) [Group H] (f : G × H → G),
    (∀ (g : G) (h : H), f (g, h) = g) → f (1, 1) = 1) := rfl
-- (a set of pairs is a set of the product; `$A\times B$` of two sets is the set of the pairs
-- with their components in them)
example : claim90 = (∀ (X : Type) (S : Set (X × X)) (x : X), (∀ x : X, (x, x) ∈ S) →
    ∃ y, (x, y) ∈ S) := rfl
example : claim91 = (∀ (X Y : Type) (A : Set X) (B : Set Y) (p : X × Y), p.1 ∈ A ∧ p.2 ∈ B →
    p.1 ∈ A) := rfl
example : claim92 = (∀ (X : Type) [MetricSpace X] (A : Set X), ∀ a ∈ A, ∀ b ∈ A,
    Dist.dist a b = Dist.dist b a) := rfl
-- (the product is a type as every other: a product of it, a relation on it with its quotient,
-- a subset of it as the domain of a map)
example : claim93 = (∀ (X Y Z : Type) (q : (X × Y) × Z), ∃ p : X × Y, q.1 = p) := rfl
example : claim94 = (∀ (X Y : Type) (s : Setoid (X × Y)) (p q : X × Y), s.r p q →
    Quotient.mk s p = Quotient.mk s q) := rfl
example : claim95 = (∀ (X : Type) (S : Set (X × X)) (f : ↥S → X) (s : ↥S),
    (∀ t : ↥S, f t = (t : X × X).1) → ∃ y, (f s, y) ∈ S) := rfl

/-! A definition about a map on a product is a Lean definition for every type with two
projections and a pairing that make it the product, used at `X × X`; a set that the article
names is a definition too, and the product of two subsets under a name is a domain -/

example : @balanced = fun {X P : Type} [Pairs X X P] (f : P → X) =>
    IsProductOf (fstOf (β := X) : P → X) (sndOf (α := X) : P → X) (pairOf : X → X → P) ∧
      ∀ x y : X, f (pairOf x y) = f (pairOf y x) := rfl
example : claim96 = (∀ (X : Type) (f : X × X → X), balanced f → ∀ x y : X, f (x, y) = f (y, x)) := rfl
example : claim97 = (∀ (X Y : Type) (p q : X × Y), p.1 = q.1 ∧ p.2 = q.2 → p = q) := rfl
-- (`for all $x\in X$ and $t\in\mathbb{R}$` in the condition of the map: both variables)
example : claim98 = (∀ (X : Type) (f : X × ℝ → X), (∀ (x : X) (t : ℝ), f (x, t) = x) →
    ∀ x : X, f (x, 0) = x) := rfl
example : @S7 = fun {X Y P : Type} [Pairs X Y P] (A : Set X) (B : Set Y) (p : P) =>
    fstOf (β := Y) p ∈ A ∧ sndOf (α := X) p ∈ B := rfl
example : claim99 = (∀ (X Y : Type) (A : Set X) (B : Set Y) (f : Set.Elem (S7 A B : Set (X × Y)) → X),
    (∀ s : Set.Elem (S7 A B : Set (X × Y)), f s = (s : X × Y).1) →
    ∀ s : Set.Elem (S7 A B : Set (X × Y)), f s ∈ A) := rfl

/-! ## Operations, relations and notation of the article: a symbol that a sentence binds as a
binary operation is a variable `X → X → X`, one that it binds as a relation a variable
`X → X → Prop` (a `Setoid` where it is an equivalence relation); what is said of them is
written out -/

example : claim100 = (∀ (X : Type) (op : X → X → X), (∀ x y z : X, op (op x y) z = op x (op y z)) →
    ∀ x y z w : X, op (op (op x y) z) w = op x (op y (op z w))) := rfl
example : claim101 = (∀ (X : Type) (op : X → X → X) (e : X), (∀ x : X, op e x = x ∧ op x e = x) →
    ∀ u : X, (∀ x : X, op u x = x ∧ op x u = x) → e = u) := rfl
example : claim102 = (∀ (X : Type) (op : X → X → X), (∀ x y : X, op x y = op y x) →
    ∀ e : X, (∀ x : X, op e x = x) → ∀ x : X, op e x = x ∧ op x e = x) := rfl
example : claim103 = (∀ (X : Type) (op dm : X → X → X),
    (∀ x y z : X, op x (dm y z) = dm (op x y) (op x z)) → ∀ x : X, op x (dm x x) = dm (op x x) (op x x)) := rfl
-- (on a type with a structure, on a subset that is closed under it, on a quotient, on a product)
example : claim104 = (∀ (G : Type) [Group G] (op : G → G → G), (∀ g h : G, op g h = h * g) →
    ∀ g : G, op 1 g = g) := rfl
example : claim105 = (∀ (X : Type) (A : Set X) (op : X → X → X), (∀ a ∈ A, ∀ b ∈ A, op a b ∈ A) →
    ∀ a ∈ A, op (op a a) a ∈ A) := rfl
example : claim106 = (∀ (X : Type) (s : Setoid X) (op : Quotient s → Quotient s → Quotient s),
    (∀ p q : Quotient s, op p q = op q p) →
    ∀ x y : X, op (Quotient.mk s x) (Quotient.mk s y) = op (Quotient.mk s y) (Quotient.mk s x)) := rfl
example : claim107 = (∀ (X Y : Type) (op : X × Y → X × Y → X × Y), (∀ p : X × Y, op p p = p) →
    ∀ (x : X) (y : Y), op (x, y) (x, y) = (x, y)) := rfl

/-! An operation, a relation and a decoration that the article defines: Lean definitions -/

example : @odot = fun (X : Type) (f : X → X) (_ y : X) => f y := rfl
example : claim108 = (∀ (X : Type) (f : X → X) (x y z : X), odot f x (odot f y z) = f (f z)) := rfl
example : @bullet = fun (X : Type) (f : X → X) (x _ : X) => f x := rfl
example : claim109 = (∀ (X : Type) (f : X → X) (x y z : X), bullet f (bullet f x y) z = f (f x)) := rfl
example : claim110 = (∀ (X : Type) (R : X → X → Prop), (∀ x y z : X, R x y → R y z → R x z) →
    ∀ x y z : X, R x y ∧ R y z → R x z) := rfl
example : claim111 = (∀ (X : Type) (s : Setoid X) (q : Quotient s), ∃ x, Quotient.mk s x = q) := rfl
example : @preceq = fun (X Y : Type) (f : X → Y) (x y : X) => f x = f y := rfl
example : claim112 = (∀ (X Y : Type) (f : X → Y), Equivalence (preceq f)) := rfl
example : @tilde = fun (X : Type) (f : X → X) (x : X) => f (f x) := rfl
example : claim113 = (∀ (X : Type) (a : X) (f : X → X), tilde f a = f (f a)) := rfl

/-! A notation that a result declares: the term, or the statement, that it stands for -/

example : claim114 = (∀ (X : Type) (m : X × X → X) (x y : X), m (x, y) = m (x, y)) := rfl
example : claim115 = (∀ (X Y : Type) (f : X → Y) (x : X), f x = f x) := rfl

/-! Variables and notations of the running text: a variable that a later sentence of the
result uses comes after the type that an earlier one has taken from the text -/

example : claim116 = (∀ (W : Type) (x : W) (r : W → W), r x = x → r (r x) = x) := rfl
example : claim117 = (∀ (W : Type) (_ y : W) (r : W → W), r y = y → r (r y) = y) := rfl

/-! ## The structures that a built type has from its types: a subgroup as a type is the
group `↥H`, a subring the ring `↥S`, a subset of a space has Lean's subspace topology and
distances, and a product Lean's structures of a product. What the reading says of the
inclusion and of the projections is a theorem about these types, and is left out -/

example : claim118 = (∀ (G : Type) [Group G] (H : Subgroup G) (f : ↥H → ↥H), IsGroupHom f →
    ∀ a b : ↥H, ((f (a * b) : ↥H) : G) = ((f a * f b : ↥H) : G)) := rfl
example : claim119 = (∀ (G : Type) [Group G] (H : Subgroup G) (f : ↥H → G), IsGroupHom f → f 1 = 1) := rfl
example : claim120 = (∀ (R : Type) [Ring R] (S : Subring R) (f : ↥S → R), IsRingHom f → f 0 = 0) := rfl
example : claim121 = (∀ (X : Type) [TopologicalSpace X] (Y : Type) [TopologicalSpace Y] (A : Set X)
    (f : X → Y), Continuous f → ∀ g : ↥A → Y, (∀ a : ↥A, g a = f a) → Continuous g) := rfl
example : claim122 = (∀ (X : Type) [MetricSpace X] (A : Set X) (f : ↥A → ↥A), Isometry f →
    ∀ a b : ↥A, Dist.dist ((f a : ↥A) : X) (f b) = Dist.dist (a : X) b) := rfl
example : claim123 = (∀ (G : Type) [Group G] (H : Type) [Group H] (f : G × H → G),
    (∀ p : G × H, f p = p.1) → IsGroupHom f) := rfl
example : claim124 = (∀ (G : Type) [CommGroup G] (H : Type) [CommGroup H] (p q : G × H), p * q = q * p) := rfl
example : claim125 = (∀ (R : Type) [Ring R] (S : Type) [Ring S] (p : R × S), p + 0 = p) := rfl
example : claim126 = (∀ (X : Type) [TopologicalSpace X] (Y : Type) [TopologicalSpace Y] (f : X × Y → X),
    (∀ p : X × Y, f p = p.1) → Continuous f) := rfl

/-! A structure named with the symbols of its notation: the structure, and its own
operations and order where the symbols stand -/

example : claim127 = (∀ (G : Type) [Group G] (x y z : G), x * y * z = x * (y * z)) := rfl
example : claim128 = (∀ (G : Type) [Group G] (H : Type) [Group H] (f : G → H), IsGroupHom f →
    ∀ x y : G, f (x * y) = f x * f y) := rfl
example : claim129 = (∀ (R : Type) [CommRing R] (a b c : R), a * (b + c) = a * b + a * c) := rfl
example : claim130 = (∀ (P : Type) [PartialOrder P] (x y z : P), x ≤ y ∧ y ≤ z → x ≤ z) := rfl

/-! A relation that is an order: Mathlib's property of the relation -/

example : claim131 = (∀ (X : Type) (r : X → X → Prop), IsPartialOrder X r →
    ∀ x y : X, r x y ∧ r y x → x = y) := rfl
example : claim132 = (∀ (X : Type) (r : X → X → Prop),
    ((∀ x, r x x) ∧ ∀ x y z, r x y → r y z → r x z) → IsPreorder X r) := rfl

/-! A set that a result defines among its variables, with its elements -/

example : @A = fun (X : Type) (f : X → X) (x : X) => f x = x := rfl
example : claim133 = (∀ (X : Type) (op : X → X → X) (f : X → X), (∀ x : X, f (f x) = f x) →
    ∀ a : X, A f a → ∀ b : X, A f b → A f (f (op a b))) := rfl

/-! A notion that the article defines for a relation, an operation, a subset or a map: a
predicate of such objects, and its noun says it of an object of the noun it was defined with -/

example : @graph = fun (V : Type) (r : V → V → Prop) => (∀ x y : V, r x y → r y x) ∧ ¬∃ x, r x x := rfl
example : claim134 = (∀ (V : Type) (r : V → V → Prop), graph r → ∀ x : V, ¬r x x) := rfl
example : claim135 = (∀ (V : Type) (r : V → V → Prop), (∀ x y : V, r x y → r y x) → (∀ x : V, ¬r x x) → graph r) := rfl
example : @flat = fun (V : Type) (op : V → V → V) => ∀ x : V, op x x = x := rfl
example : claim136 = (∀ (V : Type) (op : V → V → V), flat op → ∀ x : V, op (op x x) x = x) := rfl
example : @blob = fun (X : Type) (A : Set X) => ¬∃ x, x ∉ A := rfl
example : claim137 = (∀ (X : Type) (A : Set X), blob A → ∀ B : Set X, blob B → ∀ x : X, x ∈ A ↔ x ∈ B) := rfl
example : claim138 = (∀ (X : Type) (B : Set X), ¬blob B → ∃ x, x ∉ B) := rfl
example : @flip = fun (V : Type) (f : V → V) => ∀ x : V, f (f x) = x := rfl
example : claim139 = (∀ (V : Type) (f : V → V), flip f → Function.Injective f) := rfl

/-! The words before a noun with its complement, said of an object -/

example : claim140 = (∀ (X : Type) [Finite X] (B : Set X), B.Finite) := rfl

/-! The sum and the product over the elements of a set of elements of a type: Mathlib's
`∑ᶠ x ∈ A, f x`, and over all elements of a type the sum over `Set.univ` -/

example : claim141 = (∀ (V : Type) [Finite V] (A : Set V) (f : V → ℝ),
    ∑ᶠ x ∈ A, f x ≤ ∑ᶠ x ∈ (Set.univ : Set V), |f x|) := rfl
example : claim142 = (∀ (V : Type) (A : Set V), A.Finite → ∑ᶠ _x ∈ A, (1 : ℝ) = cardOf A) := rfl
example : claim143 = (∀ (V : Type) (A : Set V), A.Finite → ∏ᶠ _x ∈ A, (1 : ℝ) = 1) := rfl
example : claim144 = (∀ (X : Type) [Finite X] (Y : Type) [Finite Y] (f : X × Y → ℝ),
    ∑ᶠ p ∈ (Set.univ : Set (X × Y)), f p =
      ∑ᶠ x ∈ (Set.univ : Set X), ∑ᶠ y ∈ (Set.univ : Set Y), f (x, y)) := rfl
example : claim145 = (∀ (G : Type) [Group G] [Finite G] (f : G → ℝ),
    ∑ᶠ g ∈ (Set.univ : Set G), f g = ∑ᶠ g ∈ (Set.univ : Set G), f g⁻¹) := rfl

/-! Notions of the article that are written with them. What the result of a definition asks
of its type beyond a structure (that it is finite) is part of the notion -/

example : @N = fun (V : Type) (r : V → V → Prop) (v w : V) => r v w := rfl
example : @regular = fun (V : Type) (r : V → V → Prop) (d : ℝ) => ∃ _ : Finite V,
    graph r ∧ Leanify.Prelude.isInt d ∧ 0 ≤ d ∧ ∀ v : V, cardOf {w | N r v w} = d := rfl
example : @eigenvalue = fun (V : Type) (c : ℝ) (r : V → V → Prop) => ∃ _ : Finite V,
    graph r ∧ ∃ f : V → ℝ, (∃ v, ¬f v = 0) ∧ ∀ v : V, ∑ᶠ w ∈ {w | N r v w}, f w = c * f v := rfl
example : claim146 = (∀ (V : Type) [Finite V] (r : V → V → Prop), graph r →
    ∀ v w : V, N r v w ↔ N r w v) := rfl
example : claim147 = (∀ (V : Type) [Finite V] (d : ℝ), Leanify.Prelude.isInt d ∧ 0 ≤ d →
    ∀ r : V → V → Prop, regular r d ∧ graph r →
      ∑ᶠ v ∈ (Set.univ : Set V), cardOf {w | N r v w} = d * cardOf (Set.univ : Set V)) := rfl
example : claim148 = (∀ (V : Type) [Finite V] (d : ℝ), Leanify.Prelude.isInt d ∧ 0 ≤ d →
    ∀ r : V → V → Prop, regular r d ∧ graph r → ∀ [Nonempty V], eigenvalue d r) := rfl

example : @centred = fun (V : Type) (f : V → ℝ) => ∃ _ : Finite V, ∑ᶠ v ∈ (Set.univ : Set V), f v = 0 := rfl
example : @null = fun (V : Type) (f : V → ℝ) => ∃ _ : Finite V, ∑ᶠ v ∈ (Set.univ : Set V), f v = 0 := rfl
example : claim149 = (∀ (V : Type) [Finite V] (f : V → ℝ), centred f → null f) := rfl

/-! A set of relations, of maps: a `Set` of Lean of such objects, with its number of elements;
a map on it is a map on its subtype, and a sum over it a sum over the subtype -/

example : claim150 = (∀ (V : Type) [Finite V] (G : Set (V → V → Prop)),
    (∀ r : V → V → Prop, r ∈ G ↔ graph r) → G.Finite) := rfl
example : claim151 = (∀ (V : Type) (F : Set (V → V)), (∀ f : V → V, f ∈ F ↔ Function.Injective f) →
    ∀ g ∈ F, Function.Injective g) := rfl
example : claim152 = (∀ (V : Type) [Finite V] (G : Set (V → V → Prop)), (∀ r : V → V → Prop, r ∈ G ↔ True) →
    ∀ H : Set (V → V → Prop), (∀ r : V → V → Prop, r ∈ H ↔ r ∈ G ∧ ∃ x, r x x) → cardOf H ≤ cardOf G) := rfl
example : claim153 = (∀ (V : Type) [Finite V] (G : Set (V → V → Prop)), (∀ r : V → V → Prop, r ∈ G ↔ True) →
    ∀ g : ↥G → ℝ, ∑ᶠ r ∈ (Set.univ : Set ↥G), g r ≤ ∑ᶠ r ∈ (Set.univ : Set ↥G), |g r|) := rfl
example : claim154 = (∀ (V : Type) [Finite V] (d : ℝ), Leanify.Prelude.isInt d ∧ 0 ≤ d →
    ∀ G : Set (V → V → Prop), (∀ r : V → V → Prop, r ∈ G ↔ regular r d ∧ graph r) →
      ∀ B : Set (V → V → Prop), (∀ r ∈ B, r ∈ G) →
        (∀ r ∈ G, r ∈ B ↔ ∃ c : ℝ, eigenvalue c r ∧ ¬c = d) → cardOf B ≤ cardOf G) := rfl

/-! The integers from one number to another, as a factor of a product, as the codomain and as
the domain of a map: numbers are real numbers, and the set is a condition on them -/

example : claim155 = (∀ (V : Type) (N : ℝ), Leanify.Prelude.isInt N ∧ 1 ≤ N →
    ∀ p : V × ℝ, Leanify.Prelude.isInt p.2 ∧ 1 ≤ p.2 ∧ p.2 ≤ N → p.2 ≤ N) := rfl
example : claim156 = (∀ (V : Type) (n : ℝ), Leanify.Prelude.isInt n ∧ 1 ≤ n →
    ∀ f : V → ℝ, (∀ v : V, Leanify.Prelude.isInt (f v) ∧ 1 ≤ f v ∧ f v ≤ n) → ∀ v : V, f v ≤ n) := rfl
example : claim157 = (∀ (V : Type) (n : ℝ), Leanify.Prelude.isInt n ∧ 2 ≤ n →
    ∀ x : ℝ → V, (∀ i : ℝ, Leanify.Prelude.isInt i ∧ 1 ≤ i ∧ i ≤ n →
        ∀ j : ℝ, Leanify.Prelude.isInt j ∧ 1 ≤ j ∧ j ≤ n → ¬i = j → ¬x i = x j) → ¬x 1 = x n) := rfl

/-! A notion with a variable of its result as a parameter: an argument of the definition
before its object, and a claim has the variable of that name there -/

example : @good = fun (G : Type) [Group G] (H : Set G) (g : G) => IsSubgroup H ∧ ∀ h ∈ H, g * h = h * g := rfl
example : claim158 = (∀ (G : Type) [Group G] (H : Subgroup G), good (H : Set G) 1) := rfl
example : @anchored = fun (X : Type) (c : X) (f : X → X) => f c = c := rfl
example : claim159 = (∀ (X : Type) (g : X → X) (c : X), anchored c g → g (g c) = c) := rfl
example : @lift = fun {V P : Type} [Pairs V ℝ P] (E : V → V → Prop) (N : ℝ) (R : P → P → Prop) =>
    (Leanify.Prelude.isInt N ∧ 1 ≤ N) ∧
      IsProductOf (fstOf (β := ℝ) : P → V) (sndOf (α := V) : P → ℝ) (pairOf : V → ℝ → P) ∧
        ∀ p : P, Leanify.Prelude.isInt ((Pairs.snd V p : ℝ)) ∧ 1 ≤ (Pairs.snd V p : ℝ) ∧ (Pairs.snd V p : ℝ) ≤ N →
          ∀ q : P, Leanify.Prelude.isInt ((Pairs.snd V q : ℝ)) ∧ 1 ≤ (Pairs.snd V q : ℝ) ∧ (Pairs.snd V q : ℝ) ≤ N →
            R p q → E ((Pairs.fst ℝ p : V)) ((Pairs.fst ℝ q : V)) := rfl
example : claim160 = (∀ (V : Type) (E : V → V → Prop) (N : ℝ), Leanify.Prelude.isInt N ∧ 1 ≤ N →
    ∀ R : V × ℝ → V × ℝ → Prop, lift E N R →
      ∀ p : V × ℝ, (Leanify.Prelude.isInt p.2 ∧ 1 ≤ p.2 ∧ p.2 ≤ N) ∧ R p p → E p.1 p.1) := rfl

/-! The largest value of a map into the numbers over the elements of a type: the number that
is a value and is at least every value (`Classical.epsilon`, which the claim needs to exist) -/

example : claim161 = (∀ (H : Type) (h : H) (u : H → ℝ), (∀ p : H, u p = 0) →
    u h ≤ Classical.epsilon fun m : ℝ => (∃ p, u p = m) ∧ ∀ y : ℝ, (∃ q, u q = y) → y ≤ m) := rfl

/-! A family of objects, one for each index: a function of the index. The indices are the
elements of a type, or the integers -/

example : claim162 = (∀ (V : Type) (N : V → V → Prop), (∀ v : V, N v v) → ∀ v : V, N v v) := rfl
example : claim163 = (∀ (V : Type) (a : ℝ → V → V),
    (∀ n : ℝ, Leanify.Prelude.isInt n → Function.Injective (a n)) → Function.Injective (a 0)) := rfl

/-! A map beside an object of its domain: its value; two maps: the composition. An operator
defined before the object it is applied to is a function of that object and the arguments -/

example : claim164 = (∀ (V : Type) (S T : V → V) (v : V), S (T v) = S (T v)) := rfl
example : @D = fun (X : Type) (g : X → ℝ) (x : X) => 2 * g x := rfl
example : claim165 = (∀ (X : Type) (g : X → ℝ) (x : X), D g x = g x + g x) := rfl

/-! A list of binders after a claim, the first outermost; a sum over the elements of a type
that satisfy a condition -/

example : claim166 = (∀ (H : Type) (N : ℝ), Leanify.Prelude.isInt N ∧ 2 ≤ N →
    ∀ (u : H → ℝ) (p : H), u p ≤ u p + N) := rfl
example : claim167 = (∀ (V : Type) [Finite V] (w : V → ℝ), 0 ≤ ∑ᶠ v ∈ {v : V | 0 < w v}, w v) := rfl

end TypeSubs.Stated
