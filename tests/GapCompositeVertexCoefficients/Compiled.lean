import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coefficients of composite vertex operators.
Regenerate the pin with

    lake exe leanify prepare tests/GapCompositeVertexCoefficients/article.tex --lean tests/GapCompositeVertexCoefficients/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCompositeVertexCoefficients.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCompositeVertexCoefficients "article.tex" "fnv1a64:93513decb9f0291c" with GapCompositeVertexCoefficients.vocabulary
