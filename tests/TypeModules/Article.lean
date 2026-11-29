import TypeModules.Compiled
import Leanify.Readable
import Leanify.Library.TypesModel

/-! # The definitions and claims of `article.tex` as Lean

The article draws on the field `types`: its sentences bind a ring or a field and modules or
vector spaces over it, types with Mathlib's `Module K V`, and its claims are stated by the
translator (`Leanify.Translate`) in Mathlib's words, `∀ (K : Type) [Field K] (V : Type)
[AddCommGroup V] [Module K V] (a : K) (v w : V), a • (v + w) = a • v + a • w`. For every
definition, a Lean definition with the symbol's name, and for every claim `K`: `claimK`
(what the sentence says), `meaningfulK` (every term in it is defined) and `obligationK`
(its premises imply both). `TypeModules/Statements.lean` compares each statement with the
one written by hand. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_semantics TypeModules "article.tex"
