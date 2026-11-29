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

end Types.Stated
