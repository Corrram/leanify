import Relations.Compiled
import Leanify.Readable

/-! # The definitions and claims of `article.tex` as Lean

For every definition, a Lean definition with the symbol's name, and for every
claim `K`: `claimK` (what the sentence says), `meaningfulK` (every term in it is
defined) and `obligationK` (its premises imply both). Each is tied to the
compiled document by a kernel-checked `rfl` theorem. A notion of two objects is a
definition of two arguments (`strictDivisor d n`). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_semantics Relations "article.tex"
