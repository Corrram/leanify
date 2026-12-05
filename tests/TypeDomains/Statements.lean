import TypeDomains.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel
import Leanify.Denote

/-! # The claims of `article.tex` as the translator states them

`#leanify_statements` writes every claim of the article as a Lean statement
(`Leanify.Translate`). Each is compared here with the statement written by hand: the two are
the same by definition (`rfl`), so the kernel checks every comparison. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements TypeDomains "article.tex"

namespace TypeDomains.Stated
open Leanify.Types

/-! ## A set as a domain: a map on a subset is a map of the subtype, and an element bound in the
subset is an element of it; `↑a` is the object that it is -/

example : claim0 = (∀ (X Y : Type) (A : Set X) (f : ↥A → Y), Function.Injective f →
    ∀ a b : ↥A, f a = f b → (a : X) = b) := rfl

example : claim1 = (∀ (G : Type) [Group G] (H : Subgroup G) (f : ↥H → ↥H) (h : ↥H), ((f h : ↥H) : G) ∈ H) := rfl

example : claim2 = (∀ (X : Type) [TopologicalSpace X] (K : Set X), IsCompact K →
    ∀ (f : ↥K → ↥K) (x : ↥K), ((f (f x) : ↥K) : X) ∈ K) := rfl

example : claim3 = (∀ (X Y : Type) (B : Set Y) (g : X → ↥B), Function.Surjective g →
    ∀ b : ↥B, ∃ x, ((g x : ↥B) : Y) = b) := rfl

example : claim4 = (∀ (G : Type) [Group G] (H : Subgroup G) (f : ↥H → ↥H), Function.Bijective f →
    ∀ h : ↥H, ∃ k, ((f k : ↥H) : G) = h) := rfl

-- (an element that is bound in the set before the map: the domain is bound where the set is)
example : claim5 = (∀ (X : Type) (A : Set X) (a : ↥A) (f : ↥A → ↥A), ((f a : ↥A) : X) ∈ A) := rfl

/-! A definition about a map on a subset: a Lean definition for every type with an inclusion
into `X` that is the domain of some set and has its distances from `X` (the inclusion is an
isometry), used at the subtype -/

example : @shrinking = fun (X : Type) [MetricSpace X] {S : Type} [Incl X S] [MetricSpace S] (f : S → S) =>
    ∃ A : Set X, (IsDomainOf (inclOf : S → X) A ∧ Isometry (inclOf : S → X)) ∧
      ∀ a b : S, Dist.dist (inclOf (f a) : X) (inclOf (f b)) ≤ Dist.dist (inclOf a : X) (inclOf b) := rfl

example : claim6 = (∀ (X : Type) [MetricSpace X] (A : Set X) (f : ↥A → ↥A), shrinking X f →
    ∀ a b : ↥A, Dist.dist ((f (f a) : ↥A) : X) (f (f b)) ≤ Dist.dist (a : X) b) := rfl

/-! A set of sets as a domain, and a set with a Greek name: an element of the domain of a set
of sets is the set that it is (`↑B`) -/

example : claim7 = (∀ (X : Type) (𝒜 : Set (Set X)) (f : ↥𝒜 → X), Function.Injective f →
    ∀ B C : ↥𝒜, f B = f C → ∀ x : X, x ∈ (B : Set X) ↔ x ∈ (C : Set X)) := rfl

example : claim8 = (∀ (X : Type) (𝒜 : Set (Set X)) (f : ↥𝒜 → X) (B : ↥𝒜),
    (∀ C : ↥𝒜, f C ∈ (C : Set X)) → ∃ x, x ∈ (B : Set X)) := rfl

example : claim9 = (∀ (X : Type) (Ω : Set X) (u : ↥Ω → ℝ), (∀ x : ↥Ω, 0 ≤ u x) →
    ∀ x : ↥Ω, 0 < u x + 1) := rfl

/-! A set that a formula of the result names, as a domain: the subtype of the set that the
definition gives for the variables of the result -/

example : @S = fun (X : Type) (f : X → X) (x : X) => f x = x := rfl

example : @B = fun (X : Type) [MetricSpace X] (p : X) (r : ℝ) (x : X) => Dist.dist x p < r := rfl

example : claim10 = (∀ (X : Type) (f : X → X) (g : Set.Elem (S f) → Set.Elem (S f)) (s : Set.Elem (S f)),
    f (g s : X) = (g s : X)) := rfl

example : claim11 = (∀ (X : Type) [MetricSpace X] (p : X) (r : ℝ), 0 < r →
    ∀ (f : Set.Elem (B p r) → Set.Elem (B p r)) (x : Set.Elem (B p r)), Dist.dist (f x : X) p < r) := rfl

/-! A subset of the set: its elements are the elements of the domain that are in it, and its
image under the map is the image of these -/

example : claim12 = (∀ (X : Type) (A : Set X) (f : ↥A → ↥A) (C : Set X), (∀ x ∈ C, x ∈ A) →
    ∀ c : ↥A, (c : X) ∈ C → ((f c : ↥A) : X) ∈ A) := rfl

example : claim13 = (∀ (X : Type) (A : Set X) (f : ↥A → X), Function.Injective f →
    ∀ C : Set X, (∀ x ∈ C, x ∈ A) → ∀ D : Set X, (∀ x ∈ D, x ∈ A) →
    (∀ y ∈ f '' {a : ↥A | (a : X) ∈ C}, y ∈ f '' {a : ↥A | (a : X) ∈ D}) → ∀ x ∈ C, x ∈ D) := rfl

example : claim14 = (∀ (X : Type) (A : Set X) (f : ↥A → ↥A) (C : Set X), (∀ x ∈ C, x ∈ A) →
    ∀ x ∈ Subtype.val '' (f '' {a : ↥A | (a : X) ∈ C}), x ∈ A) := rfl

end TypeDomains.Stated
