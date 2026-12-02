import TupleNouns.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel
import Leanify.Denote

/-! # The claims of `article.tex` as the translator states them

`#leanify_statements` writes every claim of the article as a Lean statement
(`Leanify.Translate`). Each is compared here with the statement written by hand: the two are
the same by definition (`rfl`), so the kernel checks every comparison. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements TupleNouns "article.tex"

namespace TupleNouns.Stated
open Leanify.Types

/-! ## `A dynamical system is a pair $(X,T)$ where $X$ is a compact metric space and
$T\colon X\to X$ is a continuous map.` A tuple bound by the noun is its components, bound one
by one with the names of the tuple -/

example : claim0 = (∀ (Y : Type) [MetricSpace Y] [CompactSpace Y] (S : Y → Y),
    Continuous S → Continuous (S ∘ S)) := rfl
example : claim1 = (∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X),
    Continuous T → Continuous (T ∘ T)) := rfl
example : claim2 = (∀ (Y : Type) [MetricSpace Y] [CompactSpace Y] (S : Y → Y),
    Continuous S → ∀ (y : Y), Dist.dist (S y) (S y) = 0) := rfl

/-! ## Other forms of the definition -/

-- (`A pair $(X,\rho)$ is called a pointed space if $X$ is a metric space and $\rho\in X$.`)
example : claim3 = (∀ (Z : Type) [MetricSpace Z] (z : Z), Dist.dist z z = 0) := rfl
-- (`A flow $(G,X,\varphi)$ consists of a topological group $G$, a topological space $X$ and
-- a continuous map $\varphi\colon X\to X$.`)
example : claim4 = (∀ (H : Type) [TopologicalSpace H] [Group H] [IsTopologicalGroup H] (Y : Type)
    [TopologicalSpace Y] (ψ : Y → Y), Continuous ψ → ∀ (_ : H), Continuous (ψ ∘ ψ)) := rfl
example : claim5 = (∀ (H : Type) [TopologicalSpace H] [Group H] [IsTopologicalGroup H] (Y : Type)
    [TopologicalSpace Y] (ψ : Y → Y), Continuous ψ → ∀ (h : H), h * h⁻¹ = 1) := rfl
-- (a component with a condition: `$\delta\colon X\to\mathbb{R}$ satisfies $\delta(x)\ge0$ for
-- all $x\in X$`)
example : claim6 = (∀ (X : Type) (δ : X → ℝ), (∀ (a : X), 0 ≤ δ a) → ∀ (a : X), 0 < δ a + 1) := rfl
-- (`… is a pair $(\mathfrak{g},B)$ consisting of a Lie ring $\mathfrak{g}$ and a map …`)
example : claim7 = (∀ (L : Type) [LieRing L] (_ : L → ℝ) (x : L), ⁅x, x⁆ = 0) := rfl
-- (the space before the map, as the definition states them, whatever the order of the tuple)
example : claim8 = (∀ (Y : Type) [TopologicalSpace Y] (g : Y → Y), Continuous g → Continuous (g ∘ g)) := rfl

end TupleNouns.Stated
