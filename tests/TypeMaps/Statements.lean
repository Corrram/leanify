import TypeMaps.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel

/-! # The claims of `article.tex` as the translator states them, and as Mathlib would

`#leanify_statements` writes every definition and claim of the article as a Lean statement
(`Leanify.Translate`). Each is compared here with the statement written by hand in
Mathlib's words: the two are the same by definition (`rfl`), so the kernel checks every
comparison. A change of the translator that changes a statement fails this file. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements TypeMaps "article.tex"

namespace TypeMaps.Stated
open Topology

/-! ## Maps between two types that the article binds: a map is a function, and what is
said of it is Mathlib's notion of functions -/

example : claim0 = (∀ (X Y Z : Type) (f : X → Y), Function.Injective f →
    ∀ (g : Y → Z), Function.Injective g → Function.Injective (g ∘ f)) := rfl
example : claim1 = (∀ (X Y : Type) (f : X → Y),
    Function.Bijective f → Function.Injective f ∧ Function.Surjective f) := rfl
example : claim2 = (∀ (X Y : Type) (f : X → Y) (A B : Set X) (y : Y),
    y ∈ f '' (A ∪ B) ↔ y ∈ f '' A ∨ y ∈ f '' B) := rfl
example : claim3 = (∀ (X Y : Type) (f : X → Y) (C D : Set Y) (x : X),
    x ∈ f ⁻¹' (C ∩ D) ↔ x ∈ f ⁻¹' C ∧ x ∈ f ⁻¹' D) := rfl
example : claim4 = (∀ (X Y : Type) (f : X → Y) (A : Set X) (B : Set Y),
    (∀ y : Y, y ∈ B ↔ y ∈ f '' A) → ∀ x ∈ A, x ∈ f ⁻¹' B) := rfl
example : claim5 = (∀ (X Y : Type) (f : X → Y) (A : Set X) (B : Set Y),
    (∀ y : Y, y ∈ B ↔ y ∈ f '' A) → ∀ y ∈ B, y ∈ f '' Set.univ) := rfl
example : claim6 = (∀ (X : Type) [TopologicalSpace X] (Y : Type) [TopologicalSpace Y] (f : X → Y),
    Continuous f ↔ ∀ V : Set Y, IsOpen V → IsOpen (f ⁻¹' V)) := rfl
example : claim7 = (∀ (X : Type) [TopologicalSpace X] (Y : Type) [TopologicalSpace Y] (f : X → Y),
    Continuous f → ∀ K : Set X, IsCompact K → IsCompact (f '' K)) := rfl
example : claim8 = (∀ (X : Type) [TopologicalSpace X] (Y : Type) [TopologicalSpace Y] (Z : Type)
    [TopologicalSpace Z] (f : X → Y), Continuous f → ∀ g : Y → Z, Continuous g → Continuous (g ∘ f)) := rfl
example : claim9 = (∀ (X : Type) [TopologicalSpace X] (Y : Type) [TopologicalSpace Y] (f : X → Y),
    IsHomeomorph f → Continuous f) := rfl
example : claim10 = (∀ (X : Type) [TopologicalSpace X] (Y : Type) [TopologicalSpace Y] (f : X → Y),
    IsHomeomorph f → IsOpenMap f) := rfl
-- (a map into the numbers: the classes of `ℝ` are Mathlib's instances)
example : claim11 = (∀ (X : Type) [TopologicalSpace X] [Nonempty X] [CompactSpace X] (f : X → ℝ),
    Continuous f → ∃ x, ∀ y : X, f y ≤ f x) := rfl
example : claim12 = (∀ (X : Type) [MetricSpace X] (Y : Type) [MetricSpace Y] (f : X → Y),
    Isometry f → Function.Injective f) := rfl
example : claim13 = (∀ (X : Type) [MetricSpace X] (Y : Type) [MetricSpace Y] (f : X → Y),
    Isometry f → ∀ x y : X, dist (f x) (f y) = dist x y) := rfl

/-! A homomorphism is a map that is the map of one of Mathlib's homomorphisms, which are
structures of their own there (`G →* H`, `R →+* S`). -/

example : claim14 = (∀ (G : Type) [Group G] (H : Type) [Group H] (φ : G → H),
    (∃ ψ : G →* H, ⇑ψ = φ) → φ 1 = 1) := rfl
example : claim15 = (∀ (G : Type) [Group G] (H : Type) [Group H] (φ : G → H),
    (∃ ψ : G →* H, ⇑ψ = φ) → ∀ x : G, φ x⁻¹ = (φ x)⁻¹) := rfl
example : claim16 = (∀ (G : Type) [Group G] (H : Type) [Group H] (K : Type) [Group K] (φ : G → H),
    (∃ a : G →* H, ⇑a = φ) → ∀ ψ : H → K, (∃ b : H →* K, ⇑b = ψ) → ∃ c : G →* K, ⇑c = ψ ∘ φ) := rfl
-- (the kernel is the set of the elements sent to `1`, and `\{1\}` the set of the identity)
example : claim17 = (∀ (G : Type) [Group G] (H : Type) [Group H] (φ : G → H),
    (∃ ψ : G →* H, ⇑ψ = φ) → (Function.Injective φ ↔ ∀ x : G, φ x = 1 ↔ x = 1)) := rfl
example : claim18 = (∀ (R : Type) [Ring R] (S : Type) [Ring S] (φ : R → S),
    (∃ ψ : R →+* S, ⇑ψ = φ) → ∀ x y : R, φ (x + y) = φ x + φ y) := rfl

/-! ## The scope of a phrase after an equivalence: an object that only the second side names
is bound there; one that both sides name, over the whole equivalence -/

example : claim19 = (∀ a : ℝ, 0 ≤ a ↔ ∀ y : ℝ, y ≤ a + y) := rfl
example : claim20 = (∀ a b x : ℝ, a + x ≤ b + x ↔ a ≤ b) := rfl

/-! ## Sets given by their elements: a set that a result defines takes the variables of the
result, and a numeral in a set of elements of a type is the element of the type -/

example : @A = fun (G : Type) [Group G] (g h x : G) => x = g ∨ x = h := rfl
example : claim21 = (∀ (G : Type) [Group G] (g h : G), A g h g) := rfl
example : claim22 = (∀ (G : Type) [Group G] (g h : G), A g h h) := rfl
example : claim23 = (∀ (G : Type) [Group G] (S : Set G), (∀ x : G, x ∈ S ↔ x = 1) → (1 : G) ∈ S) := rfl
example : @B = fun (a b x : ℝ) => x = a ∨ x = b := rfl
example : claim24 = (∀ a b : ℝ, B a b a) := rfl

/-! ## Normed and inner product spaces over the real numbers: two classes, the group with
its norm and the space over `ℝ` -/

example : claim25 = (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E), ‖x + y‖ ≤ ‖x‖ + ‖y‖) := rfl
example : claim26 = (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) (c : ℝ),
    ‖c • x‖ = |c| * ‖x‖) := rfl
example : claim27 = (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E), ‖x‖ = 0 ↔ x = 0) := rfl
example : claim28 = (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (x y : E),
    dist x y = ‖x - y‖) := rfl
example : claim29 = (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (x : E),
    dist x 0 = ‖x‖) := rfl
example : claim30 = (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x y : H),
    |inner ℝ x y| ≤ ‖x‖ * ‖y‖) := rfl
example : claim31 = (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x y : H),
    inner ℝ x y = inner ℝ y x) := rfl
example : claim32 = (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (x : H),
    inner ℝ x x = ‖x‖ ^ 2) := rfl
example : claim33 = (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (T : E → F), IsLinearMap ℝ T → ∀ x y : E, T (x + y) = T x + T y) := rfl
example : claim34 = (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (T : E → F), IsLinearMap ℝ T → ∀ x : E, T ((2 : ℝ) • x) = (2 : ℝ) • T x) := rfl

/-! ## Ordered sets -/

example : claim35 = (∀ (P : Type) [PartialOrder P] (x y : P), x ≤ y ∧ y ≤ x → x = y) := rfl
example : claim36 = (∀ (P : Type) [LinearOrder P] (x y : P), x ≤ y ∨ y ≤ x) := rfl
example : claim37 = (∀ (P : Type) [PartialOrder P] (x y : P), x < y ↔ x ≤ y ∧ ¬ x = y) := rfl
example : claim38 = (∀ (P : Type) [PartialOrder P] (A : Set P) (x : P), IsLUB A x → ∀ y : P, IsLUB A y → x = y) := rfl
example : claim39 = (∀ (P : Type) [Preorder P] (A : Set P) (x : P), IsGreatest A x → x ∈ upperBounds A) := rfl
example : claim40 = (∀ (P : Type) [Preorder P] (A : Set P) (x : P), IsGreatest A x → BddAbove A) := rfl
example : claim41 = (∀ (P : Type) [Preorder P] (Q : Type) [Preorder Q] (R : Type) [Preorder R] (f : P → Q),
    Monotone f → ∀ g : Q → R, Monotone g → Monotone (g ∘ f)) := rfl
example : claim42 = (∀ (X : Type) [MetricSpace X] [CompleteSpace X] (x y : X), 0 ≤ dist x y) := rfl

/-! ## Notions of two objects that the article defines: a noun with a complement and a
phrase after its noun, each a definition of two elements of the type -/

example : @root = fun (G : Type) [Group G] (g h : G) => g ^ 2 = h := rfl
example : claim43 = (∀ (G : Type) [Group G] (h g : G), root g h → g ^ 2 = h) := rfl
example : @conjugate = fun (G : Type) [Group G] (g h : G) => ∃ x : G, x * g * x⁻¹ = h := rfl
example : claim44 = (∀ (G : Type) [Group G] (g : G), conjugate g g) := rfl

/-! ## And they are the statements that Mathlib proves -/

example : claim0 := fun _ _ _ _ hf _ hg => hg.comp hf
example : claim6 := fun _ _ _ _ _ => continuous_def
example : claim7 := fun _ _ _ _ _ hf _ hK => hK.image hf
example : claim8 := fun _ _ _ _ _ _ _ hf _ hg => hg.comp hf
example : claim12 := fun _ _ _ _ _ h => h.injective

/-! ## Two types in a relation (`$G$ is isomorphic to $H$`): a statement about the types
themselves, with the structures they were bound with; Mathlib's `Nonempty (G ≃* H)` -/

-- (the hypothesis about a map between the two types is kept, though the claim does not name it)
example : claim45 = (∀ (G : Type) [Group G] (H : Type) [Group H] (φ : G → H),
    Leanify.Types.IsGroupHom φ ∧ Function.Bijective φ → Nonempty (G ≃* H)) := rfl
example : claim46 = (∀ (G : Type) [Group G] (H : Type) [Group H], Nonempty (G ≃* H) → Nonempty (H ≃* G)) := rfl
-- (of rings: an isomorphism of rings)
example : claim47 = (∀ (R : Type) [Ring R], Nonempty (R ≃+* R)) := rfl
example : claim48 = (∀ (X : Type) [TopologicalSpace X] (Y : Type) [TopologicalSpace Y],
    Nonempty (X ≃ₜ Y) ∧ IsCompact (Set.univ : Set X) → IsCompact (Set.univ : Set Y)) := rfl
example : claim49 = (∀ (X : Type) [MetricSpace X] (Y : Type) [MetricSpace Y],
    Nonempty (X ≃ᵢ Y) → Nonempty (X ≃ₜ Y)) := rfl
-- (of vector spaces over the same field: a linear isomorphism)
example : claim50 = (∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] (W : Type)
    [AddCommGroup W] [Module K W], Nonempty (V ≃ₗ[K] W) → Nonempty (W ≃ₗ[K] V)) := rfl
-- (`G\cong H`: the same statement in a formula)
example : claim51 = (∀ (G : Type) [Group G] (H : Type) [Group H] (K : Type) [Group K],
    Nonempty (G ≃* H) ∧ Nonempty (H ≃* K) → Nonempty (G ≃* K)) := rfl

end TypeMaps.Stated
