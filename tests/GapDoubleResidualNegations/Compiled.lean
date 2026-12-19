import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Two residual operations.
Regenerate the pin with

    lake exe leanify prepare tests/GapDoubleResidualNegations/article.tex --lean tests/GapDoubleResidualNegations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDoubleResidualNegations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDoubleResidualNegations "article.tex" "fnv1a64:950f78d6b10d3ff4" with GapDoubleResidualNegations.vocabulary
