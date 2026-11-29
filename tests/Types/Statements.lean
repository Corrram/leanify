import Types.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel

/-! # The claims of `article.tex` as the translator states them, and as Mathlib would

`#leanify_statements` writes every definition and claim of the article as a Lean statement
(`Leanify.Translate`). Each is compared here with the statement written by hand in
Mathlib's words: the two are the same by definition (`rfl`), so the kernel checks every
comparison. A change of the translator that changes a statement fails this file. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements Types "article.tex"

namespace Types.Stated
open Topology

/-! ## Groups -/

example : claim0 = (∀ (G : Type) [Group G] (g h : G), (g * h)⁻¹ = h⁻¹ * g⁻¹) := rfl
example : claim1 = (∀ (G : Type) [Group G] (g : G), g * 1 = g) := rfl
example : claim2 = (∀ (G : Type) [Group G] (g : G), g * g⁻¹ = 1) := rfl
example : claim3 = (∀ (G : Type) [Group G] (g : G), g ^ 2 = g * g) := rfl
example : claim4 = (∀ (G : Type) [Group G] (g : G), (g ^ 2)⁻¹ = g⁻¹ ^ 2) := rfl
example : claim5 = (∀ (G : Type) [CommGroup G] (g h : G), g * h = h * g) := rfl
example : claim6 = (∀ (G : Type) [Group G] (g : G), g⁻¹ * g = 1) := rfl
example : claim7 = (∀ (G : Type) [Group G], ∃ e : G, ∀ g : G, e * g = g) := rfl
example : claim8 = (∀ (G : Type) [Group G] [Finite G] (g : G), g * 1 = g) := rfl
example : claim9 = (∀ (G : Type) [Group G] (g : G), g * 1 = g) := rfl
example : claim10 = (∀ (H : Type) [Group H] (h : H), h * 1 = h) := rfl

/-! ## Rings and fields -/

example : claim11 = (∀ (R : Type) [CommRing R] (a b : R), (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2) := rfl
example : claim12 = (∀ (R : Type) [Ring R] (a b : R), a * (b + 1) = a * b + a) := rfl
example : claim13 = (∀ (R : Type) [Ring R] (a : R), a - a = 0) := rfl
example : claim14 = (∀ (K : Type) [Field K] (x : K), ¬ x = 0 → x * x⁻¹ = 1) := rfl

/-! ## Topological spaces: the topology is bound with the type -/

example : claim15 = (∀ (X : Type) [TopologicalSpace X] (U : Set X), IsOpen U → ∀ (V : Set X), IsOpen V → IsOpen (U ∩ V)) := rfl
example : claim16 = (∀ (X : Type) [TopologicalSpace X], IsOpen (Set.univ : Set X)) := rfl
example : claim17 = (∀ (X : Type) [TopologicalSpace X] (A : Set X), IsClosed (closure A)) := rfl
example : claim18 = (∀ (X : Type) [TopologicalSpace X] (A : Set X), IsClosed A ↔ IsOpen Aᶜ) := rfl
example : claim19 = (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (K : Set X),
    IsClosed K → IsCompact K) := rfl
example : claim20 = (∀ (X : Type) [TopologicalSpace X], IsCompact (Set.univ : Set X) →
    ∀ (K : Set X), IsClosed K → IsCompact K) := rfl

/-! ## Two topologies on one set: each is a variable, and every notion names the one it means -/

example : claim21 = (∀ (X : Type) (τ₁ τ₂ : TopologicalSpace X) (U : Set X),
    IsOpen[τ₂] U → τ₁ ≤ τ₂ → IsOpen[τ₁] U) := rfl
example : claim22 = (∀ (X : Type) (τ₁ τ₂ : TopologicalSpace X), τ₁ ≤ τ₂ ∧ τ₂ ≤ τ₁ → τ₁ = τ₂) := rfl
example : claim23 = (∀ (X : Type) (τ : TopologicalSpace X) (A : Set X), IsClosed[τ] (@closure X τ A)) := rfl

/-! ## Metric spaces -/

example : claim24 = (∀ (X : Type) [MetricSpace X] (x y : X), dist x y = dist y x) := rfl
example : claim25 = (∀ (X : Type) [MetricSpace X] (x y z : X), dist x z ≤ dist x y + dist y z) := rfl

/-! ## A notion that the article defines: it takes the type and its class -/

example : @central = fun (G : Type) [Group G] (g : G) => ∀ h : G, g * h = h * g := rfl
example : claim26 = (∀ (G : Type) [Group G], central (1 : G)) := rfl

/-! ## Wordings: an adjective with a formula in a hypothesis, several subsets, a named
Hausdorff topology -/

example : claim27 = (∀ (X : Type) (τ₁ τ₂ : TopologicalSpace X),
    (∀ (U : Set X), IsOpen[τ₂] U → IsOpen[τ₁] U) → τ₁ ≤ τ₂) := rfl
example : claim28 = (∀ (X : Type) (A B : Set X) (x : X), x ∈ A ∧ x ∈ B → x ∈ A) := rfl
example : claim29 = (∀ (X : Type) (τ : TopologicalSpace X), @T2Space X τ →
    ∀ (K : Set X), @IsCompact X τ K → IsClosed[τ] K) := rfl

/-! ## Maps between two types that the article binds: a map is a function, and what is
said of it is Mathlib's notion of functions -/

example : claim30 = (∀ (X Y Z : Type) (f : X → Y), Function.Injective f →
    ∀ (g : Y → Z), Function.Injective g → Function.Injective (g ∘ f)) := rfl
example : claim31 = (∀ (X Y : Type) (f : X → Y),
    Function.Bijective f → Function.Injective f ∧ Function.Surjective f) := rfl
example : claim32 = (∀ (X Y : Type) (f : X → Y) (A B : Set X) (y : Y),
    y ∈ f '' (A ∪ B) ↔ y ∈ f '' A ∨ y ∈ f '' B) := rfl
example : claim33 = (∀ (X Y : Type) (f : X → Y) (C D : Set Y) (x : X),
    x ∈ f ⁻¹' (C ∩ D) ↔ x ∈ f ⁻¹' C ∧ x ∈ f ⁻¹' D) := rfl
example : claim34 = (∀ (X Y : Type) (f : X → Y) (A : Set X) (B : Set Y),
    (∀ y : Y, y ∈ B ↔ y ∈ f '' A) → ∀ x ∈ A, x ∈ f ⁻¹' B) := rfl
example : claim35 = (∀ (X Y : Type) (f : X → Y) (A : Set X) (B : Set Y),
    (∀ y : Y, y ∈ B ↔ y ∈ f '' A) → ∀ y ∈ B, y ∈ f '' Set.univ) := rfl
example : claim36 = (∀ (X : Type) [TopologicalSpace X] (Y : Type) [TopologicalSpace Y] (f : X → Y),
    Continuous f ↔ ∀ V : Set Y, IsOpen V → IsOpen (f ⁻¹' V)) := rfl
example : claim37 = (∀ (X : Type) [TopologicalSpace X] (Y : Type) [TopologicalSpace Y] (f : X → Y),
    Continuous f → ∀ K : Set X, IsCompact K → IsCompact (f '' K)) := rfl
example : claim38 = (∀ (X : Type) [TopologicalSpace X] (Y : Type) [TopologicalSpace Y] (Z : Type)
    [TopologicalSpace Z] (f : X → Y), Continuous f → ∀ g : Y → Z, Continuous g → Continuous (g ∘ f)) := rfl
example : claim39 = (∀ (X : Type) [TopologicalSpace X] (Y : Type) [TopologicalSpace Y] (f : X → Y),
    IsHomeomorph f → Continuous f) := rfl
example : claim40 = (∀ (X : Type) [TopologicalSpace X] (Y : Type) [TopologicalSpace Y] (f : X → Y),
    IsHomeomorph f → IsOpenMap f) := rfl
-- (a map into the numbers: the classes of `ℝ` are Mathlib's instances)
example : claim41 = (∀ (X : Type) [TopologicalSpace X] [Nonempty X] [CompactSpace X] (f : X → ℝ),
    Continuous f → ∃ x, ∀ y : X, f y ≤ f x) := rfl
example : claim42 = (∀ (X : Type) [MetricSpace X] (Y : Type) [MetricSpace Y] (f : X → Y),
    Isometry f → Function.Injective f) := rfl
example : claim43 = (∀ (X : Type) [MetricSpace X] (Y : Type) [MetricSpace Y] (f : X → Y),
    Isometry f → ∀ x y : X, dist (f x) (f y) = dist x y) := rfl

/-! A homomorphism is a map that is the map of one of Mathlib's homomorphisms, which are
structures of their own there (`G →* H`, `R →+* S`). -/

example : claim44 = (∀ (G : Type) [Group G] (H : Type) [Group H] (φ : G → H),
    (∃ ψ : G →* H, ⇑ψ = φ) → φ 1 = 1) := rfl
example : claim45 = (∀ (G : Type) [Group G] (H : Type) [Group H] (φ : G → H),
    (∃ ψ : G →* H, ⇑ψ = φ) → ∀ x : G, φ x⁻¹ = (φ x)⁻¹) := rfl
example : claim46 = (∀ (G : Type) [Group G] (H : Type) [Group H] (K : Type) [Group K] (φ : G → H),
    (∃ a : G →* H, ⇑a = φ) → ∀ ψ : H → K, (∃ b : H →* K, ⇑b = ψ) → ∃ c : G →* K, ⇑c = ψ ∘ φ) := rfl
-- (the kernel is the set of the elements sent to `1`, and `\{1\}` the set of the identity)
example : claim47 = (∀ (G : Type) [Group G] (H : Type) [Group H] (φ : G → H),
    (∃ ψ : G →* H, ⇑ψ = φ) → (Function.Injective φ ↔ ∀ x : G, φ x = 1 ↔ x = 1)) := rfl
example : claim48 = (∀ (R : Type) [Ring R] (S : Type) [Ring S] (φ : R → S),
    (∃ ψ : R →+* S, ⇑ψ = φ) → ∀ x y : R, φ (x + y) = φ x + φ y) := rfl

/-! ## The scope of a phrase after an equivalence: an object that only the second side names
is bound there; one that both sides name, over the whole equivalence -/

example : claim49 = (∀ a : ℝ, 0 ≤ a ↔ ∀ y : ℝ, y ≤ a + y) := rfl
example : claim50 = (∀ a b x : ℝ, a + x ≤ b + x ↔ a ≤ b) := rfl

/-! ## Sets given by their elements: a set that a result defines takes the variables of the
result, and a numeral in a set of elements of a type is the element of the type -/

example : @A = fun (G : Type) [Group G] (g h x : G) => x = g ∨ x = h := rfl
example : claim51 = (∀ (G : Type) [Group G] (g h : G), A g h g) := rfl
example : claim52 = (∀ (G : Type) [Group G] (g h : G), A g h h) := rfl
example : claim53 = (∀ (G : Type) [Group G] (S : Set G), (∀ x : G, x ∈ S ↔ x = 1) → (1 : G) ∈ S) := rfl
example : @B = fun (a b x : ℝ) => x = a ∨ x = b := rfl
example : claim54 = (∀ a b : ℝ, B a b a) := rfl

/-! ## Nothing in these claims can fail to be defined -/

example : meaningful0 = True := rfl
example : meaningful14 = True := rfl

/-! ## And they are the statements that Mathlib proves -/

example : claim0 := fun _ _ g h => mul_inv_rev g h
example : claim5 := fun _ _ g h => mul_comm g h
example : claim15 := fun _ _ _ hU _ hV => hU.inter hV
example : claim16 := fun _ _ => isOpen_univ
example : claim17 := fun _ _ _ => isClosed_closure
example : claim19 := fun _ _ _ _ _ hK => hK.isCompact
example : claim21 := fun _ _ _ U hU h => h U hU
example : claim24 := fun _ _ x y => dist_comm x y
example : claim25 := fun _ _ x y z => dist_triangle x y z
example : claim26 := fun _ _ _ => by simp
example : claim27 := fun _ _ _ h => h
example : claim29 := fun _ τ h K hK => @IsCompact.isClosed _ τ h K hK
example : claim30 := fun _ _ _ _ hf _ hg => hg.comp hf
example : claim36 := fun _ _ _ _ _ => continuous_def
example : claim37 := fun _ _ _ _ _ hf _ hK => hK.image hf
example : claim38 := fun _ _ _ _ _ _ _ hf _ hg => hg.comp hf
example : claim42 := fun _ _ _ _ _ h => h.injective

end Types.Stated
