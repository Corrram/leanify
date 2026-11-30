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

/-! ## Subgroups: a subset that is the set of a `Subgroup` of Mathlib; a normal subgroup is
normal in the set that the sentence names, the whole group or a subgroup -/

example : claim0 = (∀ (G : Type) [CommGroup G] (H : Set G), IsSubgroup H → IsNormalIn Set.univ H) := rfl
example : claim1 = (∀ (G : Type) [Group G] (H : Set G), IsSubgroup H → ∀ (K : Set G), IsSubgroup K →
    IsSubgroup (H ∩ K)) := rfl
example : claim2 = (∀ (G : Type) [Group G] (N : Set G), IsNormalIn Set.univ N → IsSubgroup N) := rfl
example : claim3 = (∀ (G : Type) [Group G] (H : Set G), IsSubgroup H → ∀ (N : Set G),
    IsNormalIn Set.univ N → IsNormalIn H (H ∩ N)) := rfl
example : claim4 = (∀ (G : Type) [Group G] (H : Set G), IsSubgroup H → (1 : G) ∈ H) := rfl
example : claim5 = (∀ (G : Type) [Group G] (H : Set G), IsSubgroup H → ∀ g ∈ H, g⁻¹ ∈ H) := rfl
example : claim6 = (∀ (G : Type) [Group G], IsNormalIn Set.univ (centerOf (Set.univ : Set G))) := rfl
example : claim7 = (∀ (G : Type) [Group G], IsSubgroup (centerOf (Set.univ : Set G))) := rfl
example : claim8 = (∀ (G : Type) [Group G] (S : Set G), IsSubgroup (generatedBy S)) := rfl

/-! ## Orders and indices: numbers, `0` where they are infinite, as in Mathlib -/

example : claim9 = (∀ (G : Type) [Group G] [Finite G] (H : Set G), IsSubgroup H →
    cardOf (Set.univ : Set G) = indexIn Set.univ H * cardOf H) := rfl
example : claim10 = (∀ (G : Type) [Group G] [Finite G] (H : Set G), IsSubgroup H → H.Finite) := rfl
example : claim11 = (∀ (G : Type) [Group G] [Finite G] (g : G),
    Leanify.Prelude.isInt (orderOfElt g) ∧ Leanify.Prelude.isInt (cardOf (Set.univ : Set G)) ∧
      ∃ k : ℝ, Leanify.Prelude.isInt k ∧ cardOf (Set.univ : Set G) = orderOfElt g * k) := rfl
example : claim12 = (∀ (n : ℝ), Leanify.Prelude.isInt n ∧ 0 < n → ∀ (G : Type) [Group G],
    cardOf (Set.univ : Set G) = n → ∀ (g : G), g ^ ⌊n⌋₊ = 1) := rfl
example : claim13 = (∀ (G : Type) [Group G] (H : Set G), IsSubgroup H ∧ indexIn Set.univ H = 2 →
    IsNormalIn Set.univ H) := rfl
example : claim14 = (∀ (G : Type) [Group G] (g : G), orderOfElt g = 2 → g = g⁻¹) := rfl
example : claim15 = (∀ (G : Type) [Group G] [IsCyclic G] (H : Set G), IsSubgroup H → IsCyclicSet H) := rfl

/-! ## Elements and maps -/

example : claim16 = (∀ (G : Type) [Group G], (¬∀ (a b : G), a * b = b * a) → ∃ a b : G, ¬a * b = b * a) := rfl
example : claim17 = (∀ (G : Type) [Group G] (g h : G), g * h * g⁻¹ * h⁻¹ = 1 ↔ g * h = h * g) := rfl
example : claim18 = (∀ (G : Type) [Group G] (H : Type) [Group H] (φ : G → H), IsGroupHom φ →
    IsNormalIn Set.univ (kerOf φ)) := rfl
example : claim19 = (∀ (G : Type) [Group G] (H : Type) [Group H] (φ : G → H), IsGroupHom φ →
    IsSubgroup (Set.range φ)) := rfl

/-! ## Ideals, subrings and units: an ideal of a subring is an ideal of that subring -/

example : claim20 = (∀ (R : Type) [CommRing R] (I : Set R), IsPrimeIdealOf Set.univ I → IsIdealOf Set.univ I) := rfl
example : claim21 = (∀ (R : Type) [CommRing R] (M : Set R), IsMaximalIdealOf Set.univ M →
    IsPrimeIdealOf Set.univ M) := rfl
example : claim22 = (∀ (R : Type) [CommRing R] (I : Set R), IsIdealOf Set.univ I → ∀ (J : Set R),
    IsIdealOf Set.univ J → IsIdealOf Set.univ (I ∩ J)) := rfl
example : claim23 = (∀ (R : Type) [Ring R] (S : Set R), IsSubring S → ∀ (I : Set R), IsIdealOf Set.univ I →
    IsIdealOf S (I ∩ S)) := rfl
example : claim24 = (∀ (R : Type) [CommRing R] (S : Type) [CommRing S] (f : R → S), IsRingHom f →
    IsIdealOf Set.univ (kerZero f)) := rfl
example : claim25 = (∀ (R : Type) [Ring R] (S : Set R), IsSubring S → (1 : R) ∈ S) := rfl
example : claim26 = (∀ (K : Type) [Field K] (x : K), ¬x = 0 → IsUnit x) := rfl
example : claim27 = (∀ (K : Type) [Field K] (x : K), ¬x = 0 → IsUnitIn Set.univ x) := rfl
example : claim28 = (∀ (R : Type) [CommRing R] (u : R), IsUnitIn Set.univ u → ∀ (v : R), IsUnitIn Set.univ v →
    IsUnitIn Set.univ (u * v)) := rfl
example : claim29 = (∀ (R : Type) [CommRing R] (x : R), IsNilpotent x → IsUnit (1 + x)) := rfl
example : claim30 = (∀ (R : Type) [Ring R] (e : R), e * e = e → (1 - e) * (1 - e) = 1 - e) := rfl

/-! ## What is said of a type is said of its structure (`$G$ is infinite`: the class), and the
same words of a subset of the set (`a finite subgroup`) -/

example : claim31 = (∀ (G : Type) [Group G] (H : Set G), IsSubgroup H ∧ H.Finite → ∀ [Infinite G],
    IsSubgroup H ∧ ¬∀ g : G, g ∈ H) := rfl

/-! ## A noun of types inside a noun phrase (`of a commutative ring`) is one more type; the words
about ideals, the characteristic and the number of elements -/

example : claim32 = (∀ (R : Type) [CommRing R] (M : Set R), IsMaximalIdealOf Set.univ M →
    IsPrimeIdealOf Set.univ M) := rfl
example : claim33 = (∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] (P : Set R),
    (IsPrimeIdealOf Set.univ P ∧ ∃ x ∈ P, ¬x = 0) → IsMaximalIdealOf Set.univ P) := rfl
example : claim34 = (∀ (G : Type) [Group G] (H : Set G), (IsSubgroup H ∧ IsSubgroup H ∧ ∀ g ∈ H, g = 1) →
    IsNormalIn Set.univ H) := rfl
example : claim35 = (∀ (p : ℝ), Leanify.Prelude.isInt p ∧ 0 < p → ∀ (K : Type) [Field K], charOf K = p →
    charOn (Set.univ : Set K) = p) := rfl
example : claim36 = (∀ (G : Type) [Group G], 0 < cardOf (Set.univ : Set G) →
    Leanify.Prelude.isInt (cardOf (Set.univ : Set G)) → 2 ≤ cardOf (Set.univ : Set G) →
    (∀ (a b : ℝ), (Leanify.Prelude.isNat a ∧ Leanify.Prelude.isNat b) ∧ a * b = cardOf (Set.univ : Set G) →
      a = 1 ∨ b = 1) → IsCyclic G) := rfl
example : claim37 = (∀ (G : Type) [Group G] (g : G), 0 < orderOfElt g ∧ orderOfElt g ≤ 2 → g ^ 2 = 1) := rfl

/-! ## Sums and products of subsets -/

example : claim38 = (∀ (R : Type) [CommRing R] (I : Set R), IsIdealOf Set.univ I → ∀ (J : Set R),
    IsIdealOf Set.univ J → IsIdealOf Set.univ (setAdd I J)) := rfl
example : claim39 = (∀ (G : Type) [Group G] (H : Set G), IsSubgroup H → ∀ (N : Set G),
    IsNormalIn Set.univ N → IsSubgroup (setMul H N)) := rfl

/-! ## Sets and maps -/

example : claim40 = (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (S : Set H),
    IsOrthonormalSet S → ∀ (x y : H), (x ∈ S ∧ y ∈ S) ∧ ¬x = y → inner ℝ x y = 0) := rfl
example : claim41 = (∀ (X : Type) [MetricSpace X] (Y : Type) [MetricSpace Y] (f : X → Y),
    IsLipschitz f → UniformContinuous f) := rfl
example : claim42 = (∀ (X : Type) [MetricSpace X] (f : X → X), IsContraction f → Continuous f) := rfl
example : claim43 = (∀ (X : Type) [MetricSpace X] (Y : Type) [MetricSpace Y] (f : X → Y),
    Isometry f → Function.Injective f) := rfl
example : claim44 = (∀ (G : Type) [Group G] (φ : G → G), IsGroupHom φ ∧ Function.Bijective φ → φ 1 = 1) := rfl

end TypeSubs.Stated
