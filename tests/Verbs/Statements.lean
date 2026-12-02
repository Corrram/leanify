import Verbs.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel
import Leanify.Denote

/-! # The definitions and claims of `article.tex` as the translator states them

`#leanify_statements` writes every definition and claim of the article as a Lean statement
(`Leanify.Translate`). Each is compared here with the statement written by hand: the two are
the same by definition (`rfl`), so the kernel checks every comparison. A change of the
translator, or of how a verb of the article is read, that changes a statement fails this
file. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements Verbs "article.tex"

namespace Verbs.Stated
open Leanify.Prelude (isInt)

/-! ## A verb of two numbers: a definition of its subject and its object, named by the verb -/

example : dominates = fun (x y : ℝ) => y + 1 ≤ x := rfl
example : claim0 = dominates 5 3 := rfl
-- (`does not dominate`)
example : claim1 = ¬dominates 3 5 := rfl
-- (two subjects and two objects: each of each)
example : claim2 = (dominates 5 3 ∧ dominates 5 4 ∧ dominates 6 3 ∧ dominates 6 4) := rfl
example : claim3 = (∀ x y z : ℝ, dominates x y ∧ dominates y z → dominates x z) := rfl
example : claim4 = (∀ x : ℝ, dominates x 1 ↔ 2 ≤ x) := rfl
example : claim5 = (∀ x : ℝ, dominates x (x - 1)) := rfl
example : claim6 = (∀ x : ℝ, ¬dominates x x) := rfl

/-! ## Every, some and no object of a noun phrase, as the subject and as the object -/

-- (`every real number that dominates $1$ is positive`)
example : claim7 = (∀ x : ℝ, dominates x 1 → 0 < x) := rfl
example : claim8 = (∀ x : ℝ, isInt x ∧ 0 < x → dominates x 0) := rfl
-- (`$3$ dominates every negative integer`)
example : claim9 = (∀ x : ℝ, isInt x ∧ x < 0 → dominates 3 x) := rfl
example : claim10 = (∃ x : ℝ, dominates x 7) := rfl
example : claim11 = (∃ x : ℝ, dominates x 7) := rfl
example : claim12 = (¬∃ x : ℝ, (isInt x ∧ x < 0) ∧ dominates x 7) := rfl
-- (`$3$ dominates a positive integer`: one of them)
example : claim13 = (∃ x : ℝ, (isInt x ∧ 0 < x) ∧ dominates 3 x) := rfl
example : claim14 = (∀ x : ℝ, ∃ y : ℝ, dominates x y) := rfl
example : claim15 = (¬∃ x : ℝ, ∀ y : ℝ, dominates x y) := rfl
-- (`every real number that dominates $1$ dominates $0$`: the verb after `that` is a condition)
example : claim16 = (∀ x : ℝ, dominates x 1 → dominates x 0) := rfl
example : claim17 = (∃ x : ℝ, isInt x ∧ dominates x 2 ∧ dominates 5 x) := rfl
example : claim18 = (∀ x : ℝ, ∃ y : ℝ, dominates y x) := rfl

/-! ## The other forms of the definition: `is said to beat`, the letters of the result, in a
definition without `We say that`, with an adverb, and without an object -/

example : beats = fun (x y : ℝ) => y + 2 ≤ x := rfl
example : outdoes = fun (x y : ℝ) => y < x := rfl
-- (the condition uses the verb defined before)
example : strictlyDominates = fun (x y : ℝ) => dominates x y ∧ ¬x = y + 1 := rfl
example : fades = fun (x : ℝ) => x = 0 := rfl
example : claim19 = beats 5 3 := rfl
example : claim20 = ¬beats 3 2 := rfl
example : claim21 = (∀ x y : ℝ, beats x y → strictlyDominates x y) := rfl
example : claim22 = (∀ x y : ℝ, beats x y → outdoes x y) := rfl
example : claim23 = ¬strictlyDominates 3 2 := rfl
example : claim24 = fades 0 := rfl
example : claim25 = ¬fades 1 := rfl
example : claim26 = (∀ x : ℝ, fades x → isInt x) := rfl

/-! ## Verbs of the elements of a type: one Lean definition that takes the type and its
classes, used for the elements of every type that has them -/

example : @commutesWith = fun (G : Type) [Group G] (g h : G) => g * h = h * g := rfl
example : @fixes = fun (G : Type) [Group G] (g h : G) => g * h * g⁻¹ = h := rfl
example : @splits = fun (G : Type) [Group G] (g : G) => g ^ 2 = 1 := rfl
example : @centralizes = fun (G : Type) [Group G] (g : G) (A : Set G) => ∀ a ∈ A, g * a = a * g := rfl
example : @annihilates = fun (R : Type) [Ring R] (a b : R) => a * b = 0 := rfl
example : claim27 = (∀ (G : Type) [Group G] (g : G), commutesWith g g) := rfl
-- (another letter: the same definition at `H`)
example : claim28 = (∀ (H : Type) [Group H] (a b : H), commutesWith a b → commutesWith b a) := rfl
-- (a type with a class that gives the one of the definition)
example : claim29 = (∀ (A : Type) [CommGroup A] (a b : A), commutesWith a b) := rfl
example : claim30 = (∀ (H : Type) [Group H] (a : H), commutesWith a 1) := rfl
-- (`there is an element of $H$ that commutes with every element of $H$`)
example : claim31 = (∀ (H : Type) [Group H], ∃ a : H, ∀ b : H, commutesWith a b) := rfl
example : claim32 = (∀ (H : Type) [Group H] (a b : H), fixes a b ↔ commutesWith a b) := rfl
example : claim33 = (∀ (H : Type) [Group H] (a : H),
    (∀ b : H, commutesWith a b) → ∀ b : H, fixes a b) := rfl
example : claim34 = (∀ (H : Type) [Group H] (a : H),
    splits a ∧ ¬a = 1 → ¬commutesWith a a⁻¹ ∨ a = a⁻¹) := rfl
example : claim35 = (∀ (H : Type) [Group H] (a : H), splits a → commutesWith a 1) := rfl
example : claim36 = (∀ (H : Type) [Group H] (B : Set H), centralizes 1 B) := rfl
-- (the ring of a field)
example : claim37 = (∀ (K : Type) [Field K] (a b : K), annihilates a b ∧ ¬a = 0 → b = 0) := rfl

/-! ## The verb in its other forms: after `is` and before `by` (the subject and the object
change places), and on `-ing` -/

-- (`$3$ is dominated by $5$`)
example : claim38 = dominates 5 3 := rfl
example : claim39 = ¬dominates 3 5 := rfl
-- (`every real number dominated by $0$`, `every real number dominating $1$`)
example : claim40 = (∀ x : ℝ, dominates 0 x → x < 0) := rfl
example : claim41 = (∀ x : ℝ, dominates x 1 → 0 < x) := rfl
-- (`Let $x$ be a real number dominating $2$`, `… that dominates $2$`: a hypothesis on `x`)
example : claim42 = (∀ x : ℝ, dominates x 2 → dominates x 1) := rfl
example : claim43 = (∀ x : ℝ, dominates x 2 → 2 < x) := rfl
-- (`is dominated by every positive integer`, `by some real number`)
example : claim44 = (∀ y : ℝ, isInt y ∧ 0 < y → dominates y 0) := rfl
example : claim45 = (∀ x : ℝ, ∃ y : ℝ, dominates y x) := rfl
-- (`is not dominated by any negative integer`, `is dominated by no negative integer`: by none)
example : claim46 = (∀ y : ℝ, isInt y ∧ y < 0 → ¬dominates y 0) := rfl
example : claim47 = (∀ y : ℝ, isInt y ∧ y < 0 → ¬dominates y 0) := rfl
-- (`there is a real number dominated by every positive integer`)
example : claim48 = (∃ x : ℝ, ∀ y : ℝ, isInt y ∧ 0 < y → dominates y x) := rfl
example : claim49 = (∀ (H : Type) [Group H] (a : H), fixes a 1) := rfl
-- (`every element of $H$ commuting with $a$ is fixed by $a$`)
example : claim50 = (∀ (H : Type) [Group H] (a b : H), commutesWith b a → fixes a b) := rfl
example : claim51 = (∀ (H : Type) [Group H] (a : H), fixes a 1) := rfl
-- (`let $b$ be an element of $H$ that commutes with $a$`)
example : claim52 = (∀ (H : Type) [Group H] (a b : H), commutesWith b a → fixes a b) := rfl

/-! ## Every, some and no object in a clause of a longer sentence -/

example : claim53 = (∀ x : ℝ, (∀ y : ℝ, isInt y ∧ 0 < y → dominates y x) → x ≤ 0) := rfl
example : claim54 = (∀ x : ℝ, (∃ y : ℝ, (isInt y ∧ 0 < y) ∧ dominates y x) → ∃ y : ℝ, dominates y x) := rfl
example : claim55 = (∀ x : ℝ, (¬∃ y : ℝ, (isInt y ∧ 0 < y) ∧ dominates y x) → 0 < x) := rfl
-- (`not every real number dominates $0$`)
example : claim56 = (¬∀ x : ℝ, dominates x 0) := rfl
-- (two clauses with `and`: two claims)
example : claim57 = (∀ x : ℝ, isInt x ∧ 0 < x → dominates x 0) := rfl
example : claim58 = (∃ x : ℝ, dominates x 7) := rfl
example : claim59 = (∀ x : ℝ, dominates x 1 → 1 < x) := rfl
example : claim60 = (∃ y : ℝ, ∀ x : ℝ, isInt x ∧ 0 < x → dominates x y) := rfl
example : claim61 = (∀ (H : Type) [Group H], splits (1 : H)) := rfl
example : claim62 = (∀ (H : Type) [Group H] (a : H), splits a → commutesWith a 1) := rfl
example : claim63 = (∀ (H : Type) [Group H] (a : H),
    (∀ b : H, commutesWith b a) → ∀ b : H, fixes b a) := rfl

/-! ## `not` with a sense that the sentence states: neither of two, none of the objects -/

example : claim64 = (¬dominates 1 3 ∧ ¬dominates 2 3) := rfl
example : claim65 = (¬dominates 1 3 ∧ ¬dominates 1 4) := rfl
-- (`does not dominate $3$ or $4$`: neither)
example : claim66 = (¬dominates 1 3 ∧ ¬dominates 1 4) := rfl
-- (`does not dominate any positive integer`: none of them)
example : claim67 = (∀ x : ℝ, isInt x ∧ 0 < x → ¬dominates 0 x) := rfl

end Verbs.Stated
