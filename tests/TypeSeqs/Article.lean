import TypeSeqs.Compiled
import Leanify.Readable
import Leanify.Library.TypesModel

/-! # The claims of `article.tex` as Lean

A sequence of elements of a type that a sentence binds is a variable `x : ℝ → X`, meant at
the natural numbers (as a sequence of real numbers is in the core), and its notions are
Mathlib's of the sequence `fun n : ℕ => x n`: `SeqTendsto x a` is `Filter.Tendsto … atTop
(nhds a)`, `IsCauchySeq x` is `CauchySeq …`. For every claim `K`: `claimK` (what the
sentence says), `meaningfulK` (every term in it is defined) and `obligationK` (its premises
imply both). `TypeSeqs/Statements.lean` compares each statement with the one written by
hand. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_semantics TypeSeqs "article.tex"
