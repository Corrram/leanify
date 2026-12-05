import TypeIdeals.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel
import Leanify.Denote

/-! # The claims of `article.tex` as the translator states them

`#leanify_statements` writes every claim of the article as a Lean statement
(`Leanify.Translate`). Each is compared here with the statement written by hand: the two are
the same by definition (`rfl`), so the kernel checks every comparison. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements TypeIdeals "article.tex"

namespace TypeIdeals.Stated
open Leanify.Types

/-! ## Ideals, subrings and units: an ideal of a subring is an ideal of that subring -/

example : claim0 = (∀ (R : Type) [CommRing R] (I : Ideal R) [I.IsPrime], IsIdealOf Set.univ (I : Set R)) := rfl

example : claim1 = (∀ (R : Type) [CommRing R] (M : Ideal R) [M.IsMaximal],
    IsPrimeIdealOf Set.univ (M : Set R)) := rfl

example : claim2 = (∀ (R : Type) [CommRing R] (I J : Ideal R), IsIdealOf Set.univ ((I : Set R) ∩ J)) := rfl

example : claim3 = (∀ (R : Type) [Ring R] (S : Subring R) (I : Set R), IsIdealOf Set.univ I →
    IsIdealOf (S : Set R) (I ∩ S)) := rfl

example : claim4 = (∀ (R : Type) [CommRing R] (S : Type) [CommRing S] (f : R → S), IsRingHom f →
    IsIdealOf Set.univ (kerZero f)) := rfl

example : claim5 = (∀ (R : Type) [Ring R] (S : Subring R), (1 : R) ∈ S) := rfl

example : claim6 = (∀ (K : Type) [Field K] (x : K), ¬x = 0 → IsUnit x) := rfl

example : claim7 = (∀ (K : Type) [Field K] (x : K), ¬x = 0 → IsUnitIn Set.univ x) := rfl

example : claim8 = (∀ (R : Type) [CommRing R] (u : R), IsUnitIn Set.univ u → ∀ (v : R), IsUnitIn Set.univ v →
    IsUnitIn Set.univ (u * v)) := rfl

example : claim9 = (∀ (R : Type) [CommRing R] (x : R), IsNilpotent x → IsUnit (1 + x)) := rfl

example : claim10 = (∀ (R : Type) [Ring R] (e : R), e * e = e → (1 - e) * (1 - e) = 1 - e) := rfl

/-! ## What is said of a type is said of its structure (`$G$ is infinite`: the class), and the
same words of a subset of the set (`a finite subgroup`) -/

example : claim11 = (∀ (G : Type) [Group G] (H : Subgroup G), (H : Set G).Finite → ∀ [Infinite G],
    IsSubgroup (H : Set G) ∧ ¬∀ g : G, g ∈ H) := rfl

/-! ## A noun of types inside a noun phrase (`of a commutative ring`) is one more type; the words
about ideals, the characteristic and the number of elements -/

example : claim12 = (∀ (R : Type) [CommRing R] (M : Ideal R) [M.IsMaximal],
    IsPrimeIdealOf Set.univ (M : Set R)) := rfl

example : claim13 = (∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] (P : Ideal R) [P.IsPrime],
    (∃ x ∈ P, ¬x = 0) → IsMaximalIdealOf Set.univ (P : Set R)) := rfl

example : claim14 = (∀ (G : Type) [Group G] (H : Subgroup G), IsSubgroup (H : Set G) → (∀ g ∈ H, g = 1) →
    IsNormalIn Set.univ (H : Set G)) := rfl

example : claim15 = (∀ (p : ℝ), Leanify.Prelude.isInt p ∧ 0 < p → ∀ (K : Type) [Field K], charOf K = p →
    charOn (Set.univ : Set K) = p) := rfl

example : claim16 = (∀ (G : Type) [Group G], 0 < cardOf (Set.univ : Set G) →
    Leanify.Prelude.isInt (cardOf (Set.univ : Set G)) → 2 ≤ cardOf (Set.univ : Set G) →
    (∀ (a b : ℝ), (Leanify.Prelude.isNat a ∧ Leanify.Prelude.isNat b) ∧ a * b = cardOf (Set.univ : Set G) →
      a = 1 ∨ b = 1) → IsCyclic G) := rfl

example : claim17 = (∀ (G : Type) [Group G] (g : G), 0 < orderOfElt g ∧ orderOfElt g ≤ 2 → g ^ 2 = 1) := rfl

/-! ## Sums and products of subsets -/

example : claim18 = (∀ (R : Type) [CommRing R] (I J : Ideal R),
    IsIdealOf Set.univ (setAdd (I : Set R) J)) := rfl

example : claim19 = (∀ (G : Type) [Group G] (H N : Subgroup G) [N.Normal],
    IsSubgroup (setMul (H : Set G) N)) := rfl

/-! ## Sets and maps -/

example : claim20 = (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (S : Set H),
    IsOrthonormalSet S → ∀ (x y : H), (x ∈ S ∧ y ∈ S) ∧ ¬x = y → inner ℝ x y = 0) := rfl

example : claim21 = (∀ (X : Type) [MetricSpace X] (Y : Type) [MetricSpace Y] (f : X → Y),
    IsLipschitz f → UniformContinuous f) := rfl

example : claim22 = (∀ (X : Type) [MetricSpace X] (f : X → X), IsContraction f → Continuous f) := rfl

example : claim23 = (∀ (X : Type) [MetricSpace X] (Y : Type) [MetricSpace Y] (f : X → Y),
    Isometry f → Function.Injective f) := rfl

example : claim24 = (∀ (G : Type) [Group G] (φ : G → G), IsGroupHom φ ∧ Function.Bijective φ → φ 1 = 1) := rfl

/-! ## A vector space whose field is not named: over every field -/

example : claim25 = (∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] (U : Set V),
    IsSubspace K U → ∀ (W : Set V), IsSubspace K W → IsSubspace K (U ∩ W)) := rfl

example : claim26 = (∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] [Module.Finite K V]
    (W : Set V), IsSubspace K W → (0 : V) ∈ W) := rfl

end TypeIdeals.Stated
