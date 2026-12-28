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

example : claim15 = (∀ (G : Type) [Group G] (g : G) (n : ℝ), Leanify.Prelude.isInt n →
    g ^ ⌊-n⌋ = (g ^ ⌊n⌋)⁻¹) := rfl

example : claim16 = (∀ (G : Type) [Group G] [IsCyclic G] (H : Subgroup G), IsCyclicSet (H : Set G)) := rfl

/-! ## Elements and maps -/

example : claim17 = (∀ (G : Type) [Group G], (¬∀ (a b : G), a * b = b * a) → ∃ a b : G, ¬a * b = b * a) := rfl

example : claim18 = (∀ (G : Type) [Group G] (g h : G), g * h * g⁻¹ * h⁻¹ = 1 ↔ g * h = h * g) := rfl

example : claim19 = (∀ (G : Type) [Group G] (H : Type) [Group H] (φ : G → H), IsGroupHom φ →
    IsNormalIn Set.univ (kerOf φ)) := rfl

example : claim20 = (∀ (G : Type) [Group G] (H : Type) [Group H] (φ : G → H), IsGroupHom φ →
    IsSubgroup (Set.range φ)) := rfl

end TypeSubs.Stated
