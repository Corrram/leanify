import TypeKinds.Compiled
import Leanify.Readable
import Leanify.Library.TypesModel

/-! # The claims of `article.tex` as Lean

A type that a sentence binds with a noun of the field `types` has Mathlib's classes of that
noun (`a principal ideal domain`: `CommRing`, `IsDomain`, `IsPrincipalIdealRing`), and an
adjective is a class of Mathlib too (`noetherian`: `IsNoetherianRing`). For every claim `K`:
`claimK`, `meaningfulK` and `obligationK`. `TypeKinds/Statements.lean` compares each
statement with the one written by hand. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_semantics TypeKinds "article.tex"
