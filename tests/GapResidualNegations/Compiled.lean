import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Residual negations.
Regenerate the pin with

    lake exe leanify prepare tests/GapResidualNegations/article.tex --lean tests/GapResidualNegations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapResidualNegations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapResidualNegations "article.tex" "fnv1a64:c67bce81772a1a65" with GapResidualNegations.vocabulary
