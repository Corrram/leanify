import TypeComplex.Compiled
import Leanify.Readable
import Leanify.Library.TypesModel
import Leanify.Library.ComplexModel

/-! # The claims of `article.tex` as Lean

A space over the complex numbers is a type that a sentence binds with Mathlib's classes
over `ℂ` (`Module ℂ V`, `NormedSpace ℂ X`, `InnerProductSpace ℂ H`). The complex numbers
are one type of the two fields `types` and `complex` (`Vocab.sameType`): a scalar of the
space is a complex number with the arithmetic of the field `complex`. For every claim `K`:
`claimK`, `meaningfulK` and `obligationK`. `TypeComplex/Statements.lean` compares each
statement with the one written by hand. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_semantics TypeComplex "article.tex"
