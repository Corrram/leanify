import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): An enriched two-cell is determined by its underlying cell.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnderlyingEnrichedCells/article.tex --lean tests/GapUnderlyingEnrichedCells/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnderlyingEnrichedCells.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnderlyingEnrichedCells "article.tex" "fnv1a64:96e2f622508e97c9" with GapUnderlyingEnrichedCells.vocabulary
