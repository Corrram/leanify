import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Basic

/-! # The meaning of the field `types`

The constants of the field are written for every type with the classes they need. Each
is Mathlib's notion: where Mathlib has it as notation (`x * y`) or with the structure as
an instance (`IsOpen`), the declaration here names it, as an abbreviation that the
statements of claims write out (`Leanify.Translate.tidy`), so that a claim reads
`(g * h)⁻¹ = h⁻¹ * g⁻¹` and `IsOpen[τ] U`. -/

namespace Leanify.Types

variable {α : Type}

abbrev mul [Mul α] (x y : α) : α := x * y
abbrev inv [Inv α] (x : α) : α := x⁻¹
/-- `x ^ n` for a natural number `n` given as a real number (the claim asks that it is one). -/
noncomputable abbrev npow [Monoid α] (x : α) (n : ℝ) : α := x ^ ⌊n⌋₊
abbrev add [Add α] (x y : α) : α := x + y
abbrev neg [Neg α] (x : α) : α := -x
abbrev sub [Sub α] (x y : α) : α := x - y
noncomputable abbrev dist [Dist α] (x y : α) : ℝ := Dist.dist x y

/-! A topology that the article names (`Let $\tau$ be a topology on $X$`) is a variable
`τ : TopologicalSpace α`, and every notion takes it as an argument. -/

abbrev IsOpenIn (τ : TopologicalSpace α) (U : Set α) : Prop := @IsOpen α τ U
abbrev IsClosedIn (τ : TopologicalSpace α) (U : Set α) : Prop := @IsClosed α τ U
abbrev IsCompactIn (τ : TopologicalSpace α) (U : Set α) : Prop := @IsCompact α τ U
abbrev DenseIn (τ : TopologicalSpace α) (U : Set α) : Prop := @Dense α τ U
abbrev closureIn (τ : TopologicalSpace α) (U : Set α) : Set α := @closure α τ U
abbrev interiorIn (τ : TopologicalSpace α) (U : Set α) : Set α := @interior α τ U
/-- `τ` is finer than `σ`: every `σ`-open set is `τ`-open (Mathlib's order of topologies). -/
abbrev Finer (τ σ : TopologicalSpace α) : Prop := τ ≤ σ
abbrev HausdorffIn (τ : TopologicalSpace α) : Prop := @T2Space α τ
abbrev CompactIn (τ : TopologicalSpace α) : Prop := @CompactSpace α τ
abbrev ConnectedIn (τ : TopologicalSpace α) : Prop := @ConnectedSpace α τ
abbrev DiscreteIn (τ : TopologicalSpace α) : Prop := @DiscreteTopology α τ

end Leanify.Types
