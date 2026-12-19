import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The fiber of a presheaf and the image of its unit.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresheafFiberComparisons/article.tex --lean tests/GapPresheafFiberComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresheafFiberComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresheafFiberComparisons "article.tex" "fnv1a64:56c2c6d348920049" with GapPresheafFiberComparisons.vocabulary
