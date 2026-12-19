import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Elementary embeddings and their underlying maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapElementaryMapComparisons/article.tex --lean tests/GapElementaryMapComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapElementaryMapComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapElementaryMapComparisons "article.tex" "fnv1a64:4f01c030a834ea99" with GapElementaryMapComparisons.vocabulary
