import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reindexing products.
Regenerate the pin with

    lake exe leanify prepare tests/GapFanIndexComparisons/article.tex --lean tests/GapFanIndexComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFanIndexComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFanIndexComparisons "article.tex" "fnv1a64:022547af5b3c4b5a" with GapFanIndexComparisons.vocabulary
