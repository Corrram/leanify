import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Integral closure and square-zero extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapFlatClosureComparison/article.tex --lean tests/GapFlatClosureComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFlatClosureComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFlatClosureComparison "article.tex" "fnv1a64:ca4f68d66c4eb630" with GapFlatClosureComparison.vocabulary
