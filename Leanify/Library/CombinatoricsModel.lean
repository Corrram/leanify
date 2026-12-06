import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Factorial.SuperFactorial
import Mathlib.Combinatorics.Enumerative.Schroder
import Leanify.Denote

/-! # The meaning of the combinatorics vocabulary

The counting numbers of Mathlib as functions of real numbers: each takes the integer part
of its arguments (Leanify asks that they be nonnegative integers). -/

namespace Leanify.Combinatorics

/-- The `n`-th Fibonacci number. -/
noncomputable def fib (n : ℝ) : ℝ := (Nat.fib ⌊n⌋₊ : ℝ)

/-- The `n`-th Catalan number. -/
noncomputable def catalan (n : ℝ) : ℝ := (_root_.catalan ⌊n⌋₊ : ℝ)

/-- The `n`-th Bell number. -/
noncomputable def bell (n : ℝ) : ℝ := (Nat.bell ⌊n⌋₊ : ℝ)

/-- The number of derangements of `n` elements. -/
noncomputable def derangements (n : ℝ) : ℝ := (numDerangements ⌊n⌋₊ : ℝ)

/-- The number of partitions of the integer `n`. -/
noncomputable def partitions (n : ℝ) : ℝ := (Fintype.card (Nat.Partition ⌊n⌋₊) : ℝ)

/-- The Stirling number of the second kind. -/
noncomputable def stirling2 (n k : ℝ) : ℝ := (Nat.stirlingSecond ⌊n⌋₊ ⌊k⌋₊ : ℝ)

/-- The unsigned Stirling number of the first kind. -/
noncomputable def stirling1 (n k : ℝ) : ℝ := (Nat.stirlingFirst ⌊n⌋₊ ⌊k⌋₊ : ℝ)

/-- The central binomial coefficient `\binom{2n}{n}`. -/
noncomputable def centralBinom (n : ℝ) : ℝ := (Nat.centralBinom ⌊n⌋₊ : ℝ)

/-- The double factorial `n!!`. -/
noncomputable def doubleFactorial (n : ℝ) : ℝ := (Nat.doubleFactorial ⌊n⌋₊ : ℝ)

/-- The falling factorial `n (n-1) ⋯ (n-k+1)`. -/
noncomputable def descFactorial (n k : ℝ) : ℝ := (Nat.descFactorial ⌊n⌋₊ ⌊k⌋₊ : ℝ)

/-- The rising factorial `n (n+1) ⋯ (n+k-1)`. -/
noncomputable def ascFactorial (n k : ℝ) : ℝ := (Nat.ascFactorial ⌊n⌋₊ ⌊k⌋₊ : ℝ)

/-- The superfactorial `1! 2! ⋯ n!`. -/
noncomputable def superFactorial (n : ℝ) : ℝ := (Nat.superFactorial ⌊n⌋₊ : ℝ)

/-- The `n`-th large Schröder number. -/
noncomputable def largeSchroder (n : ℝ) : ℝ := (Nat.largeSchroder ⌊n⌋₊ : ℝ)

/-- The `n`-th small Schröder number. -/
noncomputable def smallSchroder (n : ℝ) : ℝ := (Nat.smallSchroder ⌊n⌋₊ : ℝ)

/-- The ways of dividing a set of `m n` elements into `m` blocks of `n` elements. -/
noncomputable def uniformBell (m n : ℝ) : ℝ := (Nat.uniformBell ⌊m⌋₊ ⌊n⌋₊ : ℝ)

end Leanify.Combinatorics
