import TypeQuotients.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel
import Leanify.Denote

/-! # The claims of `article.tex` as the translator states them

`#leanify_statements` writes every claim of the article as a Lean statement
(`Leanify.Translate`). Each is compared here with the statement written by hand: the two are
the same by definition (`rfl`), so the kernel checks every comparison. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements TypeQuotients "article.tex"

namespace TypeQuotients.Stated
open Leanify.Types

/-! ## Quotients: `$G/N$` is Mathlib's `G ⧸ N`, and `$R/I$` is `R ⧸ I` -/

example : claim0 = (∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal],
    (∀ a b : G ⧸ N, a * b = b * a) ↔ ∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ N) := rfl

example : claim1 = (∀ (R : Type) [CommRing R] (I : Ideal R),
    IsDomain (R ⧸ I) ↔ IsPrimeIdealOf Set.univ (I : Set R)) := rfl

example : claim2 = (∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal],
    cardOf (Set.univ : Set (G ⧸ N)) = indexIn Set.univ (N : Set G)) := rfl

example : claim3 = (∀ (G : Type) [CommGroup G] (H : Subgroup G) [H.Normal] (a b : G ⧸ H), a * b = b * a) := rfl

example : claim4 = (∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal] (H : Subgroup (G ⧸ N)),
    (1 : G ⧸ N) ∈ H) := rfl

example : claim5 = (∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal] [IsCyclic G], IsCyclic (G ⧸ N)) := rfl

/-! ## A ring that is a field -/

example : claim6 = (∀ (R : Type) [CommRing R] (I : Ideal R),
    IsAField (R ⧸ I) ↔ IsMaximalIdealOf Set.univ (I : Set R)) := rfl

example : claim7 = (∀ (R : Type) [CommRing R] [IsAField R], IsDomain R) := rfl

/-! ## Separation axioms by their letters, and the closure as a bar -/

example : claim8 = (∀ (X : Type) [TopologicalSpace X] [T1Space X] (x : X), IsClosed ({x} : Set X)) := rfl

example : claim9 = (∀ (X : Type) [TopologicalSpace X] [T1Space X], T0Space X) := rfl

example : claim10 = (∀ (X : Type) [TopologicalSpace X] (x : X), x ∈ closure ({x} : Set X)) := rfl

end TypeQuotients.Stated
