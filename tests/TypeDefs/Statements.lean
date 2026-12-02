import TypeDefs.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel

/-! # The definitions and claims of `article.tex` as the translator states them

`#leanify_statements` writes every definition and claim of the article as a Lean statement
(`Leanify.Translate`). Each is compared here with the statement written by hand: the two are
the same by definition (`rfl`), so the kernel checks every comparison. A change of the
translator that changes a statement fails this file. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements TypeDefs "article.tex"

namespace TypeDefs.Stated

/-! ## A notion of the elements of a group: one Lean definition that takes the group, used
for the elements of every group -/

example : @central = fun (G : Type) [Group G] (g : G) => ∀ h : G, g * h = h * g := rfl
example : claim0 = (∀ (G : Type) [Group G], central (1 : G)) := rfl
-- (another letter: the same definition at `H`)
example : claim1 = (∀ (H : Type) [Group H] (h : H), central h → central h⁻¹) := rfl
-- (a type with a class that gives the one of the definition: the group of `CommGroup A`)
example : claim2 = (∀ (A : Type) [CommGroup A] (a : A), central a) := rfl
-- (at two types in one claim)
example : claim3 = (∀ (G : Type) [Group G] (H : Type) [Group H] (φ : G → H),
    Leanify.Types.IsGroupHom φ ∧ Function.Surjective φ → ∀ g : G, central g → central (φ g)) := rfl
example : claim4 = (∀ (H : Type) [Group H] (h : H), ¬central h → ¬h = 1) := rfl

/-! ## Functions of the elements: the type is no argument of the function in the article,
and the first argument of the Lean definition -/

example : @c = fun (G : Type) [Group G] (g h : G) => g * h * g⁻¹ * h⁻¹ := rfl
example : claim5 = (∀ (H : Type) [Group H] (h : H), c h h = 1) := rfl
example : claim6 = (∀ (A : Type) [CommGroup A] (a b : A), c a b = 1) := rfl
example : @B = fun (X : Type) [MetricSpace X] (x : X) (r : ℝ) (y : X) => dist x y < r := rfl
example : claim7 = (∀ (Y : Type) [MetricSpace Y] (y : Y) (r : ℝ), 0 < r → B y r y) := rfl

/-! ## Notions of a type: a statement about the type with the structure it was bound with
(`boolean R` is about the ring structure of `R` that Lean finds, not about some ring
structure on the set) -/

example : @trivial = fun (G : Type) [Group G] => ∀ g : G, g = 1 := rfl
example : @boolean = fun (R : Type) [Ring R] => ∀ x : R, x ^ 2 = x := rfl
example : @reduced = fun (R : Type) [Ring R] => ∀ x : R, x ^ 2 = 0 → x = 0 := rfl
example : @domain = fun (R : Type) [Ring R] => ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0 := rfl
example : claim8 = (∀ (H : Type) [Group H], trivial H → ∀ g h : H, g = h) := rfl
example : claim9 = (∀ (H : Type) [Group H], trivial H → ∀ h : H, central h) := rfl
example : claim10 = (∀ (H : Type) [Group H], ¬trivial H → ∃ h : H, ¬h = 1) := rfl
example : claim11 = (∀ (R : Type) [Ring R], boolean R → reduced R) := rfl
example : claim12 = (∀ (R : Type) [Ring R], boolean R → ∀ x : R, x ^ 3 = x) := rfl
-- (a noun of types that the article defines: the classes of its subject and the notion)
example : claim13 = (∀ (R : Type) [Ring R], domain R → reduced R) := rfl
-- (the ring of a field)
example : claim14 = (∀ (K : Type) [Field K], domain K) := rfl
example : claim15 = (∀ (D : Type) [Ring D], domain D → ∀ x : D, x ^ 2 = 0 → x = 0) := rfl

/-! ## Properties of a type that are classes of Mathlib -/

example : claim16 = (∀ (X : Type) [MetricSpace X], T2Space X) := rfl
example : claim17 = (∀ (X : Type) [MetricSpace X] [CompactSpace X], CompleteSpace X) := rfl
example : claim18 = (∀ (X : Type) [TopologicalSpace X] [T2Space X] (K : Set X), IsCompact K → IsClosed K) := rfl

/-! ## Notions of subsets and of maps between two types -/

example : @clopen = fun (X : Type) [TopologicalSpace X] (A : Set X) => IsOpen A ∧ IsClosed A := rfl
example : claim19 = (∀ (Y : Type) [TopologicalSpace Y] (A : Set Y), clopen A → clopen Aᶜ) := rfl
example : @short = fun (X : Type) [MetricSpace X] (Y : Type) [MetricSpace Y] (f : X → Y) =>
    ∀ x y : X, dist (f x) (f y) ≤ dist x y := rfl
example : claim20 = (∀ (Y : Type) [MetricSpace Y] (Z : Type) [MetricSpace Z] (g : Y → Z), short g → Continuous g) := rfl
example : claim21 = (∀ (X : Type) [MetricSpace X] (Y : Type) [MetricSpace Y] (f : X → Y), Isometry f → short f) := rfl

/-! ## Wordings -/

example : claim22 = (∀ (R : Type) [CommRing R] (x y : R), x = y → x ^ 2 = y ^ 2) := rfl
example : claim23 = (∀ (K : Type) [Field K] (x : K), ¬x = 0 → x * x⁻¹ = 1) := rfl

/-! ## Each use is meaningful: a definition about a type has no condition on the type beyond
its classes, which Lean finds -/

example : meaningful1 = True := rfl
example : meaningful8 = True := rfl
example : meaningful14 = True := rfl

/-! ## Mathlib proves them -/

example : claim0 := fun _ _ h => by simp
example : claim2 := fun _ _ a h => mul_comm a h
example : claim5 := fun _ _ h => by show h * h * h⁻¹ * h⁻¹ = 1; simp
example : claim6 := fun _ _ a b => by show a * b * a⁻¹ * b⁻¹ = 1; rw [mul_comm a b]; simp
example : claim7 := fun _ _ y r hr => by show dist y y < r; simpa using hr
example : claim11 := fun _ _ h x hx => (h x).symm.trans hx
example : claim14 := fun _ _ _ _ h => mul_eq_zero.mp h
example : claim16 := fun _ _ => inferInstance
example : claim17 := fun _ _ _ => inferInstance
example : claim18 := fun _ _ _ _ hK => hK.isClosed
example : claim19 := fun _ _ _ h => ⟨h.2.isOpen_compl, h.1.isClosed_compl⟩
example : claim21 := fun _ _ _ _ _ hf x y => (hf.dist_eq x y).le
example : claim23 := fun _ _ _ hx => mul_inv_cancel₀ hx

/-! ## A notion with an object before its name (`$h$-stable`): a definition of the subject
and of that object -/

example : @stable = fun (G : Type) [Group G] (g h : G) => h * g = g * h := rfl
example : claim24 = (∀ (H : Type) [Group H] (a : H), stable a a) := rfl
-- (a numeral as the subject: the element of the type of whose elements the words are said)
example : claim25 = (∀ (H : Type) [Group H] (a : H), stable 1 a) := rfl
example : claim26 = (∀ (H : Type) [Group H] (a x : H), stable x a → stable x a⁻¹) := rfl
-- (a numeral as the object before the name)
example : claim27 = (∀ (H : Type) [Group H] (x : H), stable x 1) := rfl
example : claim28 = (∀ (A : Type) [CommGroup A] (a b : A), stable a b) := rfl

/-! ## What the structure of a type is said to be (`$G$ is abelian`, `$K$ is commutative`):
a statement about the multiplication that the type has, not another structure on it -/

example : claim29 = (∀ (G : Type) [Group G], trivial G → ∀ a b : G, a * b = b * a) := rfl
example : claim30 = (∀ (G : Type) [Group G], (∀ g : G, g ^ 2 = 1) → ∀ a b : G, a * b = b * a) := rfl
example : claim31 = (∀ (K : Type) [Field K] (a b : K), a * b = b * a) := rfl
example : claim32 = (∀ (G : Type) [Group G], (¬∀ a b : G, a * b = b * a) → ∃ g : G, ¬g = 1) := rfl

/-! ## A type without a letter (`there is a trivial group`, `there is no null field`): some
type, or no type, with the classes of the noun -/

example : @null = fun (R : Type) [Ring R] => ∀ x : R, x = 0 := rfl
example : claim33 = (∃ (G : Type) (_ : Group G), trivial G) := rfl
-- (`there is a group that is not trivial`)
example : claim34 = (∃ (G : Type) (_ : Group G), ¬trivial G) := rfl
example : claim35 = (¬∀ (G : Type) [Group G], trivial G) := rfl
example : claim36 = (∃ (R : Type) (_ : Ring R), boolean R) := rfl
example : claim37 = (∃ (R : Type) (_ : Ring R), null R) := rfl
-- (the ring of a field)
example : claim38 = (¬∃ (K : Type) (_ : Field K), null K) := rfl

end TypeDefs.Stated
