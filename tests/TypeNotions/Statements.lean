import TypeNotions.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel
import Leanify.Denote

/-! # The claims of `article.tex` as the translator states them

`#leanify_statements` writes every claim of the article as a Lean statement
(`Leanify.Translate`). Each is compared here with the statement written by hand: the two are
the same by definition (`rfl`), so the kernel checks every comparison. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements TypeNotions "article.tex"

namespace TypeNotions.Stated
open Leanify.Types

/-! A notion that the article defines for a relation, an operation, a subset or a map: a
predicate of such objects, and its noun says it of an object of the noun it was defined with -/

example : @graph = fun (V : Type) (r : V → V → Prop) => (∀ x y : V, r x y → r y x) ∧ ¬∃ x, r x x := rfl

example : claim0 = (∀ (V : Type) (r : V → V → Prop), graph r → ∀ x : V, ¬r x x) := rfl

example : claim1 = (∀ (V : Type) (r : V → V → Prop), (∀ x y : V, r x y → r y x) → (∀ x : V, ¬r x x) → graph r) := rfl

example : @flat = fun (V : Type) (op : V → V → V) => ∀ x : V, op x x = x := rfl

example : claim2 = (∀ (V : Type) (op : V → V → V), flat op → ∀ x : V, op (op x x) x = x) := rfl

example : @blob = fun (X : Type) (A : Set X) => ¬∃ x, x ∉ A := rfl

example : claim3 = (∀ (X : Type) (A : Set X), blob A → ∀ B : Set X, blob B → ∀ x : X, x ∈ A ↔ x ∈ B) := rfl

example : claim4 = (∀ (X : Type) (B : Set X), ¬blob B → ∃ x, x ∉ B) := rfl

example : @flip = fun (V : Type) (f : V → V) => ∀ x : V, f (f x) = x := rfl

example : claim5 = (∀ (V : Type) (f : V → V), flip f → Function.Injective f) := rfl

/-! The words before a noun with its complement, said of an object -/

example : claim6 = (∀ (X : Type) [Finite X] (B : Set X), B.Finite) := rfl

/-! The sum and the product over the elements of a set of elements of a type: Mathlib's
`∑ᶠ x ∈ A, f x`, and over all elements of a type the sum over `Set.univ` -/

example : claim7 = (∀ (V : Type) [Finite V] (A : Set V) (f : V → ℝ),
    ∑ᶠ x ∈ A, f x ≤ ∑ᶠ x ∈ (Set.univ : Set V), |f x|) := rfl

example : claim8 = (∀ (V : Type) (A : Set V), A.Finite → ∑ᶠ _x ∈ A, (1 : ℝ) = cardOf A) := rfl

example : claim9 = (∀ (V : Type) (A : Set V), A.Finite → ∏ᶠ _x ∈ A, (1 : ℝ) = 1) := rfl

example : claim10 = (∀ (X : Type) [Finite X] (Y : Type) [Finite Y] (f : X × Y → ℝ),
    ∑ᶠ p ∈ (Set.univ : Set (X × Y)), f p =
      ∑ᶠ x ∈ (Set.univ : Set X), ∑ᶠ y ∈ (Set.univ : Set Y), f (x, y)) := rfl

example : claim11 = (∀ (G : Type) [Group G] [Finite G] (f : G → ℝ),
    ∑ᶠ g ∈ (Set.univ : Set G), f g = ∑ᶠ g ∈ (Set.univ : Set G), f g⁻¹) := rfl

/-! Notions of the article that are written with them. What the result of a definition asks
of its type beyond a structure (that it is finite) is part of the notion -/

example : @N = fun (V : Type) (r : V → V → Prop) (v w : V) => r v w := rfl

example : @regular = fun (V : Type) (r : V → V → Prop) (d : ℝ) => ∃ _ : Finite V,
    graph r ∧ Leanify.Prelude.isInt d ∧ 0 ≤ d ∧ ∀ v : V, cardOf {w | N r v w} = d := rfl

example : @eigenvalue = fun (V : Type) (c : ℝ) (r : V → V → Prop) => ∃ _ : Finite V,
    graph r ∧ ∃ f : V → ℝ, (∃ v, ¬f v = 0) ∧ ∀ v : V, ∑ᶠ w ∈ {w | N r v w}, f w = c * f v := rfl

example : claim12 = (∀ (V : Type) [Finite V] (r : V → V → Prop), graph r →
    ∀ v w : V, N r v w ↔ N r w v) := rfl

example : claim13 = (∀ (V : Type) [Finite V] (d : ℝ), Leanify.Prelude.isInt d ∧ 0 ≤ d →
    ∀ r : V → V → Prop, regular r d ∧ graph r →
      ∑ᶠ v ∈ (Set.univ : Set V), cardOf {w | N r v w} = d * cardOf (Set.univ : Set V)) := rfl

example : claim14 = (∀ (V : Type) [Finite V] (d : ℝ), Leanify.Prelude.isInt d ∧ 0 ≤ d →
    ∀ r : V → V → Prop, regular r d ∧ graph r → ∀ [Nonempty V], eigenvalue d r) := rfl

example : @centred = fun (V : Type) (f : V → ℝ) => ∃ _ : Finite V, ∑ᶠ v ∈ (Set.univ : Set V), f v = 0 := rfl

example : @null = fun (V : Type) (f : V → ℝ) => ∃ _ : Finite V, ∑ᶠ v ∈ (Set.univ : Set V), f v = 0 := rfl

example : claim15 = (∀ (V : Type) [Finite V] (f : V → ℝ), centred f → null f) := rfl

/-! A set of relations, of maps: a `Set` of Lean of such objects, with its number of elements;
a map on it is a map on its subtype, and a sum over it a sum over the subtype -/

example : claim16 = (∀ (V : Type) [Finite V] (G : Set (V → V → Prop)),
    (∀ r : V → V → Prop, r ∈ G ↔ graph r) → G.Finite) := rfl

example : claim17 = (∀ (V : Type) (F : Set (V → V)), (∀ f : V → V, f ∈ F ↔ Function.Injective f) →
    ∀ g ∈ F, Function.Injective g) := rfl

example : claim18 = (∀ (V : Type) [Finite V] (G : Set (V → V → Prop)), (∀ r : V → V → Prop, r ∈ G ↔ True) →
    ∀ H : Set (V → V → Prop), (∀ r : V → V → Prop, r ∈ H ↔ r ∈ G ∧ ∃ x, r x x) → cardOf H ≤ cardOf G) := rfl

example : claim19 = (∀ (V : Type) [Finite V] (G : Set (V → V → Prop)), (∀ r : V → V → Prop, r ∈ G ↔ True) →
    ∀ g : ↥G → ℝ, ∑ᶠ r ∈ (Set.univ : Set ↥G), g r ≤ ∑ᶠ r ∈ (Set.univ : Set ↥G), |g r|) := rfl

example : claim20 = (∀ (V : Type) [Finite V] (d : ℝ), Leanify.Prelude.isInt d ∧ 0 ≤ d →
    ∀ G : Set (V → V → Prop), (∀ r : V → V → Prop, r ∈ G ↔ regular r d ∧ graph r) →
      ∀ B : Set (V → V → Prop), (∀ r ∈ B, r ∈ G) →
        (∀ r ∈ G, r ∈ B ↔ ∃ c : ℝ, eigenvalue c r ∧ ¬c = d) → cardOf B ≤ cardOf G) := rfl

/-! The integers from one number to another, as a factor of a product, as the codomain and as
the domain of a map: numbers are real numbers, and the set is a condition on them -/

example : claim21 = (∀ (V : Type) (N : ℝ), Leanify.Prelude.isInt N ∧ 1 ≤ N →
    ∀ p : V × ℝ, Leanify.Prelude.isInt p.2 ∧ 1 ≤ p.2 ∧ p.2 ≤ N → p.2 ≤ N) := rfl

example : claim22 = (∀ (V : Type) (n : ℝ), Leanify.Prelude.isInt n ∧ 1 ≤ n →
    ∀ f : V → ℝ, (∀ v : V, Leanify.Prelude.isInt (f v) ∧ 1 ≤ f v ∧ f v ≤ n) → ∀ v : V, f v ≤ n) := rfl

example : claim23 = (∀ (V : Type) (n : ℝ), Leanify.Prelude.isInt n ∧ 2 ≤ n →
    ∀ x : ℝ → V, (∀ i : ℝ, Leanify.Prelude.isInt i ∧ 1 ≤ i ∧ i ≤ n →
        ∀ j : ℝ, Leanify.Prelude.isInt j ∧ 1 ≤ j ∧ j ≤ n → ¬i = j → ¬x i = x j) → ¬x 1 = x n) := rfl

/-! A notion with a variable of its result as a parameter: an argument of the definition
before its object, and a claim has the variable of that name there -/

example : @good = fun (G : Type) [Group G] (H : Set G) (g : G) => IsSubgroup H ∧ ∀ h ∈ H, g * h = h * g := rfl

example : claim24 = (∀ (G : Type) [Group G] (H : Subgroup G), good (H : Set G) 1) := rfl

example : @anchored = fun (X : Type) (c : X) (f : X → X) => f c = c := rfl

example : claim25 = (∀ (X : Type) (g : X → X) (c : X), anchored c g → g (g c) = c) := rfl

example : @lift = fun {V P : Type} [Pairs V ℝ P] (E : V → V → Prop) (N : ℝ) (R : P → P → Prop) =>
    (Leanify.Prelude.isInt N ∧ 1 ≤ N) ∧
      IsProductOf (fstOf (β := ℝ) : P → V) (sndOf (α := V) : P → ℝ) (pairOf : V → ℝ → P) ∧
        ∀ p : P, Leanify.Prelude.isInt ((Pairs.snd V p : ℝ)) ∧ 1 ≤ (Pairs.snd V p : ℝ) ∧ (Pairs.snd V p : ℝ) ≤ N →
          ∀ q : P, Leanify.Prelude.isInt ((Pairs.snd V q : ℝ)) ∧ 1 ≤ (Pairs.snd V q : ℝ) ∧ (Pairs.snd V q : ℝ) ≤ N →
            R p q → E ((Pairs.fst ℝ p : V)) ((Pairs.fst ℝ q : V)) := rfl

example : claim26 = (∀ (V : Type) (E : V → V → Prop) (N : ℝ), Leanify.Prelude.isInt N ∧ 1 ≤ N →
    ∀ R : V × ℝ → V × ℝ → Prop, lift E N R →
      ∀ p : V × ℝ, (Leanify.Prelude.isInt p.2 ∧ 1 ≤ p.2 ∧ p.2 ≤ N) ∧ R p p → E p.1 p.1) := rfl

/-! The largest value of a map into the numbers over the elements of a type: the number that
is a value and is at least every value (`Classical.epsilon`, which the claim needs to exist) -/

example : claim27 = (∀ (H : Type) (h : H) (u : H → ℝ), (∀ p : H, u p = 0) →
    u h ≤ Classical.epsilon fun m : ℝ => (∃ p, u p = m) ∧ ∀ y : ℝ, (∃ q, u q = y) → y ≤ m) := rfl

/-! A family of objects, one for each index: a function of the index. The indices are the
elements of a type, or the integers -/

example : claim28 = (∀ (V : Type) (N : V → V → Prop), (∀ v : V, N v v) → ∀ v : V, N v v) := rfl

example : claim29 = (∀ (V : Type) (a : ℝ → V → V),
    (∀ n : ℝ, Leanify.Prelude.isInt n → Function.Injective (a n)) → Function.Injective (a 0)) := rfl

/-! A map beside an object of its domain: its value; two maps: the composition. An operator
defined before the object it is applied to is a function of that object and the arguments -/

example : claim30 = (∀ (V : Type) (S T : V → V) (v : V), S (T v) = S (T v)) := rfl

example : @D = fun (X : Type) (g : X → ℝ) (x : X) => 2 * g x := rfl

example : claim31 = (∀ (X : Type) (g : X → ℝ) (x : X), D g x = g x + g x) := rfl

/-! A list of binders after a claim, the first outermost; a sum over the elements of a type
that satisfy a condition -/

example : claim32 = (∀ (H : Type) (N : ℝ), Leanify.Prelude.isInt N ∧ 2 ≤ N →
    ∀ (u : H → ℝ) (p : H), u p ≤ u p + N) := rfl

example : claim33 = (∀ (V : Type) [Finite V] (w : V → ℝ), 0 ≤ ∑ᶠ v ∈ {v : V | 0 < w v}, w v) := rfl

end TypeNotions.Stated
