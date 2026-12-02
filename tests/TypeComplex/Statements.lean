import TypeComplex.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel
import Leanify.Library.ComplexModel
import Leanify.Denote

/-! # The claims of `article.tex` as the translator states them

`#leanify_statements` writes every claim of the article as a Lean statement
(`Leanify.Translate`). Each is compared here with the statement written by hand: the two are
the same by definition (`rfl`), so the kernel checks every comparison. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements TypeComplex "article.tex"

namespace TypeComplex.Stated
open Leanify.Types

/-! ## Complex vector spaces: `Module ℂ V`, with the complex numbers of the field `complex` as
its scalars -/

example : claim0 = (∀ (V : Type) [AddCommGroup V] [Module ℂ V] (v : V) (c : ℂ), c • (v + v) = c • v + c • v) := rfl
example : claim1 = (∀ (V : Type) [AddCommGroup V] [Module ℂ V] (W : Type) [AddCommGroup W] [Module ℂ W]
    (T : V → W), IsLinearMap ℂ T → ∀ (c : ℂ) (v : V), T (c • v) = c • T v) := rfl

/-! ## Complex normed spaces: `NormedSpace ℂ X`, which gives the module (`a subspace`) -/

-- (`$|c|$` of a complex number: its modulus)
example : claim2 = (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (x : X) (c : ℂ), ‖c • x‖ = ‖c‖ * ‖x‖) := rfl
example : claim3 = (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (x : ℝ → X),
    IsCauchySeq x → ∃ a : X, SeqTendsto x a) := rfl
example : claim4 = (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (U : Set X),
    IsSubspace ℂ U → (0 : X) ∈ U) := rfl

/-! ## Complex inner product spaces: the inner product is a complex number -/

example : claim5 = (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (x y : H),
    inner ℂ (x + y) x = inner ℂ x x + inner ℂ y x) := rfl
example : claim6 = (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x y : H) (c : ℂ),
    inner ℂ x (c • y) = c * inner ℂ x y) := rfl
-- (a bar over a term: the conjugate of its value)
example : claim7 = (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x y : H),
    inner ℂ x y = (starRingEnd ℂ) (inner ℂ y x)) := rfl
example : claim8 = (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x y : H),
    ‖inner ℂ x y‖ ≤ ‖x‖ * ‖y‖) := rfl
-- (a real number where a complex number is expected: `(r : ℂ)`)
example : claim9 = (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x : H),
    inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ)) := rfl

end TypeComplex.Stated
