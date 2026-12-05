import TypeProducts.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel
import Leanify.Denote

/-! # The claims of `article.tex` as the translator states them

`#leanify_statements` writes every claim of the article as a Lean statement
(`Leanify.Translate`). Each is compared here with the statement written by hand: the two are
the same by definition (`rfl`), so the kernel checks every comparison. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements TypeProducts "article.tex"

namespace TypeProducts.Stated
open Leanify.Types

/-! ## The product of two types: `$X\times Y$` is Lean's `X × Y`, the components `$p_1$`,
`$p_2$` are `p.1`, `p.2`, and `$(x,y)$` is the pair -/

example : claim0 = (∀ (X Y : Type) (p : X × Y), (p.1, p.2) = p) := rfl

example : claim1 = (∀ (X Y : Type) (x : X) (y : Y), ∃ p : X × Y, p.1 = x ∧ p.2 = y) := rfl

-- (a map on a product is a map of that type; its two arguments are a pair)
example : claim2 = (∀ (X Y Z : Type) (f : X × Y → Z), Function.Injective f →
    ∀ (x u : X) (y v : Y), f (x, y) = f (u, v) → x = u) := rfl

example : claim3 = (∀ (X Y : Type) (g : X → X × Y) (x : X), ∃ y : Y, (g x).2 = y) := rfl

example : claim4 = (∀ (G : Type) [Group G] (H : Type) [Group H] (f : G × H → G),
    (∀ (g : G) (h : H), f (g, h) = g) → f (1, 1) = 1) := rfl

-- (a set of pairs is a set of the product; `$A\times B$` of two sets is the set of the pairs
-- with their components in them)
example : claim5 = (∀ (X : Type) (S : Set (X × X)) (x : X), (∀ x : X, (x, x) ∈ S) →
    ∃ y, (x, y) ∈ S) := rfl

example : claim6 = (∀ (X Y : Type) (A : Set X) (B : Set Y) (p : X × Y), p.1 ∈ A ∧ p.2 ∈ B →
    p.1 ∈ A) := rfl

example : claim7 = (∀ (X : Type) [MetricSpace X] (A : Set X), ∀ a ∈ A, ∀ b ∈ A,
    Dist.dist a b = Dist.dist b a) := rfl

-- (the product is a type as every other: a product of it, a relation on it with its quotient,
-- a subset of it as the domain of a map)
example : claim8 = (∀ (X Y Z : Type) (q : (X × Y) × Z), ∃ p : X × Y, q.1 = p) := rfl

example : claim9 = (∀ (X Y : Type) (s : Setoid (X × Y)) (p q : X × Y), s.r p q →
    Quotient.mk s p = Quotient.mk s q) := rfl

example : claim10 = (∀ (X : Type) (S : Set (X × X)) (f : ↥S → X) (s : ↥S),
    (∀ t : ↥S, f t = (t : X × X).1) → ∃ y, (f s, y) ∈ S) := rfl

/-! A definition about a map on a product is a Lean definition for every type with two
projections and a pairing that make it the product, used at `X × X`; a set that the article
names is a definition too, and the product of two subsets under a name is a domain -/

example : @balanced = fun {X P : Type} [Pairs X X P] (f : P → X) =>
    IsProductOf (fstOf (β := X) : P → X) (sndOf (α := X) : P → X) (pairOf : X → X → P) ∧
      ∀ x y : X, f (pairOf x y) = f (pairOf y x) := rfl

example : claim11 = (∀ (X : Type) (f : X × X → X), balanced f → ∀ x y : X, f (x, y) = f (y, x)) := rfl

example : claim12 = (∀ (X Y : Type) (p q : X × Y), p.1 = q.1 ∧ p.2 = q.2 → p = q) := rfl

-- (`for all $x\in X$ and $t\in\mathbb{R}$` in the condition of the map: both variables)
example : claim13 = (∀ (X : Type) (f : X × ℝ → X), (∀ (x : X) (t : ℝ), f (x, t) = x) →
    ∀ x : X, f (x, 0) = x) := rfl

example : @S = fun {X Y P : Type} [Pairs X Y P] (A : Set X) (B : Set Y) (p : P) =>
    fstOf (β := Y) p ∈ A ∧ sndOf (α := X) p ∈ B := rfl

example : claim14 = (∀ (X Y : Type) (A : Set X) (B : Set Y) (f : Set.Elem (S A B : Set (X × Y)) → X),
    (∀ s : Set.Elem (S A B : Set (X × Y)), f s = (s : X × Y).1) →
    ∀ s : Set.Elem (S A B : Set (X × Y)), f s ∈ A) := rfl

end TypeProducts.Stated
