import TypeBuilt.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel
import Leanify.Denote

/-! # The claims of `article.tex` as the translator states them

`#leanify_statements` writes every claim of the article as a Lean statement
(`Leanify.Translate`). Each is compared here with the statement written by hand: the two are
the same by definition (`rfl`), so the kernel checks every comparison. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements TypeBuilt "article.tex"

namespace TypeBuilt.Stated
open Leanify.Types

/-! ## The structures that a built type has from its types: a subgroup as a type is the
group `↥H`, a subring the ring `↥S`, a subset of a space has Lean's subspace topology and
distances, and a product Lean's structures of a product. What the reading says of the
inclusion and of the projections is a theorem about these types, and is left out -/

example : claim0 = (∀ (G : Type) [Group G] (H : Subgroup G) (f : ↥H → ↥H), IsGroupHom f →
    ∀ a b : ↥H, ((f (a * b) : ↥H) : G) = ((f a * f b : ↥H) : G)) := rfl

example : claim1 = (∀ (G : Type) [Group G] (H : Subgroup G) (f : ↥H → G), IsGroupHom f → f 1 = 1) := rfl

example : claim2 = (∀ (R : Type) [Ring R] (S : Subring R) (f : ↥S → R), IsRingHom f → f 0 = 0) := rfl

example : claim3 = (∀ (X : Type) [TopologicalSpace X] (Y : Type) [TopologicalSpace Y] (A : Set X)
    (f : X → Y), Continuous f → ∀ g : ↥A → Y, (∀ a : ↥A, g a = f a) → Continuous g) := rfl

example : claim4 = (∀ (X : Type) [MetricSpace X] (A : Set X) (f : ↥A → ↥A), Isometry f →
    ∀ a b : ↥A, Dist.dist ((f a : ↥A) : X) (f b) = Dist.dist (a : X) b) := rfl

example : claim5 = (∀ (G : Type) [Group G] (H : Type) [Group H] (f : G × H → G),
    (∀ p : G × H, f p = p.1) → IsGroupHom f) := rfl

example : claim6 = (∀ (G : Type) [CommGroup G] (H : Type) [CommGroup H] (p q : G × H), p * q = q * p) := rfl

example : claim7 = (∀ (R : Type) [Ring R] (S : Type) [Ring S] (p : R × S), p + 0 = p) := rfl

example : claim8 = (∀ (X : Type) [TopologicalSpace X] (Y : Type) [TopologicalSpace Y] (f : X × Y → X),
    (∀ p : X × Y, f p = p.1) → Continuous f) := rfl

/-! A structure named with the symbols of its notation: the structure, and its own
operations and order where the symbols stand -/

example : claim9 = (∀ (G : Type) [Group G] (x y z : G), x * y * z = x * (y * z)) := rfl

example : claim10 = (∀ (G : Type) [Group G] (H : Type) [Group H] (f : G → H), IsGroupHom f →
    ∀ x y : G, f (x * y) = f x * f y) := rfl

example : claim11 = (∀ (R : Type) [CommRing R] (a b c : R), a * (b + c) = a * b + a * c) := rfl

example : claim12 = (∀ (P : Type) [PartialOrder P] (x y z : P), x ≤ y ∧ y ≤ z → x ≤ z) := rfl

/-! A relation that is an order: Mathlib's property of the relation -/

example : claim13 = (∀ (X : Type) (r : X → X → Prop), IsPartialOrder X r →
    ∀ x y : X, r x y ∧ r y x → x = y) := rfl

example : claim14 = (∀ (X : Type) (r : X → X → Prop),
    ((∀ x, r x x) ∧ ∀ x y z, r x y → r y z → r x z) → IsPreorder X r) := rfl

/-! A set that a result defines among its variables, with its elements -/

example : @A = fun (X : Type) (f : X → X) (x : X) => f x = x := rfl

example : claim15 = (∀ (X : Type) (op : X → X → X) (f : X → X), (∀ x : X, f (f x) = f x) →
    ∀ a : X, A f a → ∀ b : X, A f b → A f (f (op a b))) := rfl

end TypeBuilt.Stated
