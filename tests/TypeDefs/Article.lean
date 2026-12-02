import TypeDefs.Compiled
import Leanify.Readable
import Leanify.Library.TypesModel

/-! # The definitions and claims of `article.tex` as Lean

The article draws on the field `types`: its sentences bind types with the classes of
Mathlib, and its definitions are about these types. Each is a Lean definition that takes its
types and their classes as its first arguments, `central : {G : Type} → [Group G] → G →
Prop`, and the claims use it at the types they are about. For every definition, a Lean
definition with the symbol's name, and for every claim `K`: `claimK` (what the sentence
says), `meaningfulK` (every term in it is defined) and `obligationK` (its premises imply
both). `TypeDefs/Statements.lean` compares each statement with the one written by hand. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_semantics TypeDefs "article.tex"
