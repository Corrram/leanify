import TypeNotations.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel
import Leanify.Denote

/-! # The claims of `article.tex` as the translator states them

`#leanify_statements` writes every claim of the article as a Lean statement
(`Leanify.Translate`). Each is compared here with the statement written by hand: the two are
the same by definition (`rfl`), so the kernel checks every comparison. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements TypeNotations "article.tex"

namespace TypeNotations.Stated
open Leanify.Types

/-! ## Operations, relations and notation of the article: a symbol that a sentence binds as a
binary operation is a variable `X → X → X`, one that it binds as a relation a variable
`X → X → Prop` (a `Setoid` where it is an equivalence relation); what is said of them is
written out -/

example : claim0 = (∀ (X : Type) (op : X → X → X), (∀ x y z : X, op (op x y) z = op x (op y z)) →
    ∀ x y z w : X, op (op (op x y) z) w = op x (op y (op z w))) := rfl

example : claim1 = (∀ (X : Type) (op : X → X → X) (e : X), (∀ x : X, op e x = x ∧ op x e = x) →
    ∀ u : X, (∀ x : X, op u x = x ∧ op x u = x) → e = u) := rfl

example : claim2 = (∀ (X : Type) (op : X → X → X), (∀ x y : X, op x y = op y x) →
    ∀ e : X, (∀ x : X, op e x = x) → ∀ x : X, op e x = x ∧ op x e = x) := rfl

example : claim3 = (∀ (X : Type) (op dm : X → X → X),
    (∀ x y z : X, op x (dm y z) = dm (op x y) (op x z)) → ∀ x : X, op x (dm x x) = dm (op x x) (op x x)) := rfl

-- (on a type with a structure, on a subset that is closed under it, on a quotient, on a product)
example : claim4 = (∀ (G : Type) [Group G] (op : G → G → G), (∀ g h : G, op g h = h * g) →
    ∀ g : G, op 1 g = g) := rfl

example : claim5 = (∀ (X : Type) (A : Set X) (op : X → X → X), (∀ a ∈ A, ∀ b ∈ A, op a b ∈ A) →
    ∀ a ∈ A, op (op a a) a ∈ A) := rfl

example : claim6 = (∀ (X : Type) (s : Setoid X) (op : Quotient s → Quotient s → Quotient s),
    (∀ p q : Quotient s, op p q = op q p) →
    ∀ x y : X, op (Quotient.mk s x) (Quotient.mk s y) = op (Quotient.mk s y) (Quotient.mk s x)) := rfl

example : claim7 = (∀ (X Y : Type) (op : X × Y → X × Y → X × Y), (∀ p : X × Y, op p p = p) →
    ∀ (x : X) (y : Y), op (x, y) (x, y) = (x, y)) := rfl

/-! An operation, a relation and a decoration that the article defines: Lean definitions -/

example : @odot = fun (X : Type) (f : X → X) (_ y : X) => f y := rfl

example : claim8 = (∀ (X : Type) (f : X → X) (x y z : X), odot f x (odot f y z) = f (f z)) := rfl

example : @bullet = fun (X : Type) (f : X → X) (x _ : X) => f x := rfl

example : claim9 = (∀ (X : Type) (f : X → X) (x y z : X), bullet f (bullet f x y) z = f (f x)) := rfl

example : claim10 = (∀ (X : Type) (R : X → X → Prop), (∀ x y z : X, R x y → R y z → R x z) →
    ∀ x y z : X, R x y ∧ R y z → R x z) := rfl

example : claim11 = (∀ (X : Type) (s : Setoid X) (q : Quotient s), ∃ x, Quotient.mk s x = q) := rfl

example : @preceq = fun (X Y : Type) (f : X → Y) (x y : X) => f x = f y := rfl

example : claim12 = (∀ (X Y : Type) (f : X → Y), Equivalence (preceq f)) := rfl

example : @tilde = fun (X : Type) (f : X → X) (x : X) => f (f x) := rfl

example : claim13 = (∀ (X : Type) (a : X) (f : X → X), tilde f a = f (f a)) := rfl

/-! A notation that a result declares: the term, or the statement, that it stands for -/

example : claim14 = (∀ (X : Type) (m : X × X → X) (x y : X), m (x, y) = m (x, y)) := rfl

example : claim15 = (∀ (X Y : Type) (f : X → Y) (x : X), f x = f x) := rfl

/-! Variables and notations of the running text: a variable that a later sentence of the
result uses comes after the type that an earlier one has taken from the text -/

example : claim16 = (∀ (W : Type) (x : W) (r : W → W), r x = x → r (r x) = x) := rfl

example : claim17 = (∀ (W : Type) (_ y : W) (r : W → W), r y = y → r (r y) = y) := rfl

end TypeNotations.Stated
