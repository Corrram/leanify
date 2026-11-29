import TypeMaps.Compiled
import Leanify.Readable
import Leanify.Library.TypesModel

/-! # The definitions and claims of `article.tex` as Lean

The article draws on the field `types`: its sentences bind types with the classes of
Mathlib, and its claims are stated by the translator (`Leanify.Translate`) in Mathlib's
words, `Continuous f ↔ ∀ V : Set Y, IsOpen V → IsOpen (f ⁻¹' V)`. For every definition, a Lean
definition with the symbol's name, and for every claim `K`: `claimK` (what the sentence
says), `meaningfulK` (every term in it is defined) and `obligationK` (its premises imply
both). `TypeMaps/Statements.lean` compares each statement with the one written by hand. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_semantics TypeMaps "article.tex"
