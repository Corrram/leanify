import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restricting the diagonal to open charts.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiberProductDiagonals/article.tex --lean tests/GapFiberProductDiagonals/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiberProductDiagonals.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiberProductDiagonals "article.tex" "fnv1a64:26040d6ffb167ef2" with GapFiberProductDiagonals.vocabulary
