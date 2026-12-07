import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Graded orders with their grade, linear categories, categories with shifts, enriched categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapOverTypes/article.tex --lean tests/GapOverTypes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOverTypes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOverTypes "article.tex" "fnv1a64:5faa16432863b14d" with GapOverTypes.vocabulary
