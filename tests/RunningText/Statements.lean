import RunningText.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel
import Leanify.Denote

/-! # The claims of `article.tex` as the translator states them

`#leanify_statements` writes every claim of the article as a Lean statement
(`Leanify.Translate`). Each is compared here with the statement written by hand: the two are
the same by definition (`rfl`), so the kernel checks every comparison. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements RunningText "article.tex"

namespace RunningText.Stated
open Leanify.Types

/-! ## Letters of a section: `Let $G$ be a group. Fix $b\in(0,1)$.` in the text before the
results. A result that uses a letter has its binder, and so has its proof -/

example : claim0 = (∀ (G : Type) [Group G] (x : G), x * x⁻¹ = 1) := rfl
example : claim1 = (∀ (b : ℝ), 0 < b ∧ b < 1 → b ^ 2 < b) := rfl
-- (the proof of that result: its steps are about the same `b`)
example : claim2 = (∀ (b : ℝ), 0 < b ∧ b < 1 → 0 < b) := rfl
example : claim3 = (∀ (b : ℝ), 0 < b ∧ b < 1 → b < 1) := rfl
example : claim4 = (∀ (b : ℝ), 0 < b ∧ b < 1 → b ^ 2 < b) := rfl
-- (a result that uses none of the letters has none of the binders)
example : claim5 = (∀ (x : ℝ), 0 ≤ x ^ 2) := rfl
-- (a binder of the result about the type of the text)
example : claim6 = (∀ (G : Type) [Group G] (g : G), g⁻¹ * g = 1) := rfl
-- (a result that binds the letter has its own: an abelian group, not the group of the text)
example : claim7 = (∀ (G : Type) [CommGroup G] (x y : G), x * y = y * x) := rfl
example : claim8 = (∀ (G : Type) [CommGroup G] (x y : G), x * y = y * x) := rfl

/-! ## Conventions: `Throughout, $K$ denotes a field.` (to the end of the article), `In this
section, $X$ is a metric space.`, `We fix a commutative ring $R$.`, `Throughout this section,
let $a>0$ be a real number.`, `We consider a topological space $Y$ and a continuous map
$f\colon Y\to Y$.` -/

example : claim9 = (∀ (K : Type) [Field K] (x : K), x + 0 = x) := rfl
example : claim10 = (∀ (X : Type) [MetricSpace X] (x y : X), Dist.dist x y = Dist.dist y x) := rfl
example : claim11 = (∀ (R : Type) [CommRing R] (x y : R), x * y = y * x) := rfl
example : claim12 = (∀ (a : ℝ), 0 < a → 0 < a ^ 2) := rfl
example : claim13 = (∀ (Y : Type) [TopologicalSpace Y] (f : Y → Y), Continuous f → Continuous (f ∘ f)) := rfl
-- (a type of the text over another one: both binders, the field of the scalars first)
example : claim14 = (∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] (v : V) (c : K),
    c • (v + v) = c • v + c • v) := rfl
-- (two letters of the text in one result)
example : claim15 = (∀ (K : Type) [Field K] (R : Type) [CommRing R] (x : R) (_ : K), x + 0 = x) := rfl
example : claim16 = (∀ (K : Type) [Field K] (R : Type) [CommRing R] (_ : R) (y : K), y + 0 = y) := rfl

/-! ## After the section: the convention of the article still holds -/

example : claim17 = (∀ (K : Type) [Field K] (x y : K), x * y = y * x) := rfl

end RunningText.Stated
