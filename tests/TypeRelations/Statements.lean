import TypeRelations.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel
import Leanify.Denote

/-! # The claims of `article.tex` as the translator states them

`#leanify_statements` writes every claim of the article as a Lean statement
(`Leanify.Translate`). Each is compared here with the statement written by hand: the two are
the same by definition (`rfl`), so the kernel checks every comparison. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements TypeRelations "article.tex"

namespace TypeRelations.Stated
open Leanify.Types

/-! ## The quotient by an equivalence relation: a variable for an equivalence relation is a
`Setoid`, `$X/{\sim}$` is Lean's `Quotient`, and `$[x]$` is `Quotient.mk` -/

example : claim0 = (∀ (X : Type) (s : Setoid X) (x y : X), s.r x y → s.r y x) := rfl

-- (a relation that is not bound as an equivalence relation: a relation)
example : claim1 = (∀ (X : Type) (R : X → X → Prop),
    ((∀ x, R x x) ∧ (∀ x y, R x y → R y x) ∧ ∀ x y z, R x y → R y z → R x z) → Equivalence R) := rfl

example : claim2 = (∀ (X : Type) (s : Setoid X) (x y : X),
    Quotient.mk s x = Quotient.mk s y ↔ s.r x y) := rfl

example : claim3 = (∀ (X : Type) (s : Setoid X) (q : Quotient s), ∃ x, Quotient.mk s x = q) := rfl

example : claim4 = (∀ (X Y : Type) (s : Setoid X) (f : X → Y) (g : Quotient s → Y),
    (∀ x, g (Quotient.mk s x) = f x) → ∀ x y : X, s.r x y → f x = f y) := rfl

example : claim5 = (∀ (X : Type) (s : Setoid X) (g : Quotient s → Quotient s) (x : X),
    ∃ y, g (Quotient.mk s x) = Quotient.mk s y) := rfl

/-! A relation that the article defines as an object: a Lean definition. The quotient by it
takes the proof that it is an equivalence relation, `Quotient ⟨r, h⟩` -/

example : @sim = fun (X Y : Type) (f : X → Y) (x y : X) => f x = f y := rfl

example : claim6 = (∀ (X Y : Type) (f : X → Y), Equivalence (sim f)) := rfl

example : claim7 = (∀ (X Y : Type) (f : X → Y) (h : Equivalence (sim1 f)) (x y : X),
    Quotient.mk ⟨sim1 f, h⟩ x = Quotient.mk ⟨sim1 f, h⟩ y ↔ f x = f y) := rfl

/-! A map that is defined by a property: the claim that there is such a map, and then every
such map -/

example : claim8 = (∀ (X Y : Type) (f : X → Y) (h : Equivalence (sim2 f)),
    ∃ g : Quotient ⟨sim2 f, h⟩ → Y, ∀ x, g (Quotient.mk _ x) = f x) := rfl

example : claim9 = (∀ (X Y : Type) (f : X → Y) (h : Equivalence (sim2 f)) (g : Quotient ⟨sim2 f, h⟩ → Y),
    (∀ x, g (Quotient.mk _ x) = f x) → Function.Injective g) := rfl

example : claim10 = (∀ (X Y : Type) (s : Setoid X) (f : X → Y), (∀ x y : X, s.r x y → f x = f y) →
    ∃ g : Quotient s → Y, ∀ x, g (Quotient.mk s x) = f x) := rfl

example : claim11 = (∀ (X Y : Type) (s : Setoid X) (f : X → Y) (g : Quotient s → Y),
    (∀ x, g (Quotient.mk s x) = f x) → ∀ q : Quotient s, (∀ x y : X, s.r x y → f x = f y) → ∃ x, g q = f x) := rfl

end TypeRelations.Stated
