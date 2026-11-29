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

end TypeSubs.Stated
