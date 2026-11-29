import TypeSeqs.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel
import Leanify.Denote

/-! # The claims of `article.tex` as the translator states them

`#leanify_statements` writes every claim of the article as a Lean statement
(`Leanify.Translate`). Each is compared here with the statement written by hand: the two are
the same by definition (`rfl`), so the kernel checks every comparison. A change of the
translator, or of how a sequence in a type is read, that changes a statement fails this
file. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements TypeSeqs "article.tex"

namespace TypeSeqs.Stated
open Leanify.Types Leanify.Prelude

/-! ## Sequences in a metric space: a sequence in `X` is a variable `x : ℝ → X`, meant at
the natural numbers -/

-- (`$(x_n)$ is convergent`: it converges to some point)
example : claim0 = (∀ (X : Type) [MetricSpace X] (x : ℝ → X), (∃ a : X, SeqTendsto x a) → IsCauchySeq x) := rfl
-- (`every convergent sequence in $X$`)
example : claim1 = (∀ (X : Type) [MetricSpace X] (x : ℝ → X), (∃ a : X, SeqTendsto x a) → IsCauchySeq x) := rfl
example : claim2 = (∀ (X : Type) [MetricSpace X] [CompleteSpace X] (x : ℝ → X),
    IsCauchySeq x → ∃ a : X, SeqTendsto x a) := rfl
example : claim3 = (∀ (X : Type) [MetricSpace X] (x : ℝ → X), IsCauchySeq x → SeqBounded x) := rfl
-- (`has a convergent subsequence`: `x_{φ(n)}` for a strictly increasing `φ` of the natural numbers)
example : claim4 = (∀ (X : Type) [MetricSpace X] [CompactSpace X] (x : ℝ → X),
    ∃ φ : ℝ → ℝ, (∀ n : ℝ, isNat n → isNat (φ n)) ∧ (∀ n : ℝ, isNat n → φ n < φ (n + 1)) ∧
      ∃ a : X, SeqTendsto (fun n => x (φ n)) a) := rfl
-- (`$d(x_n,a)\to0$`: a limit of real numbers, as the core reads it)
example : claim5 = (∀ (X : Type) [MetricSpace X] (x : ℝ → X) (a : X),
    SeqTendsto x a ↔ ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, ∀ n : ℝ, isNat n ∧ N ≤ n → isNat n ∧ |Dist.dist (x n) a - 0| < ε) := rfl
-- (`for all $n\ge N$` of the index of a sequence: the natural numbers from `N` on)
example : claim6 = (∀ (X : Type) [MetricSpace X] (x : ℝ → X) (a : X) (ε : ℝ), 0 < ε → SeqTendsto x a →
    ∃ N : ℝ, (isInt N ∧ 0 < N) ∧ ∀ n : ℝ, isNat n ∧ N ≤ n → Dist.dist (x n) a < ε) := rfl
example : claim7 = (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (x : ℝ → X),
    IsCauchySeq x → ∃ a : X, SeqTendsto x a) := rfl

/-! ## Limits in a topological space -/

example : claim8 = (∀ (X : Type) [TopologicalSpace X] (x : ℝ → X) (a : X),
    (∀ n : ℝ, isNat n → x n = a) → SeqTendsto x a) := rfl
-- (`$x_n\to a$`)
example : claim9 = (∀ (X : Type) [TopologicalSpace X] [T2Space X] (x : ℝ → X) (a b : X),
    SeqTendsto x a ∧ SeqTendsto x b → a = b) := rfl
-- (`$f(x_n)\to f(a)$`: the sequence of the values)
example : claim10 = (∀ (X : Type) [TopologicalSpace X] (Y : Type) [TopologicalSpace Y] (f : X → Y),
    Continuous f → ∀ (x : ℝ → X) (a : X), SeqTendsto x a → SeqTendsto (fun n => f (x n)) (f a)) := rfl
-- (`a sequence in $A$`: every term is in the set; `as $n\to\infty$`)
example : claim11 = (∀ (X : Type) [TopologicalSpace X] (A : Set X), IsClosed A →
    ∀ x : ℝ → X, (∀ n : ℝ, isNat n → x n ∈ A) → ∀ a : X, SeqTendsto x a → a ∈ A) := rfl
-- (`let $a$ be a limit of $(x_n)$`)
example : claim12 = (∀ (X : Type) [MetricSpace X] (x : ℝ → X) (a : X), SeqTendsto x a → IsCauchySeq x) := rfl
-- (`$\lim_{n\to\infty}x_n=a$`: the sequence converges to `a`)
example : claim13 = (∀ (X : Type) [TopologicalSpace X] [T2Space X] (x : ℝ → X) (a : X),
    SeqTendsto x a → ∃ b : X, SeqTendsto x b) := rfl

/-! ## Sequences in a normed space -/

example : claim14 = (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (x y : ℝ → X) (a b : X),
    SeqTendsto x a ∧ SeqTendsto y b → SeqTendsto (fun n => x n + y n) (a + b)) := rfl
-- (`$x_n\to0$`: the `0` of the space; `$\|x_n\|\to0$`: a limit of real numbers)
example : claim15 = (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (x : ℝ → X), SeqTendsto x 0 →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, ∀ n : ℝ, isNat n ∧ N ≤ n → isNat n ∧ |‖x n‖ - 0| < ε) := rfl

end TypeSeqs.Stated
