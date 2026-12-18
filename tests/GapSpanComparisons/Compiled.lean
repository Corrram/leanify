import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Spans and pullback squares.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpanComparisons/article.tex --lean tests/GapSpanComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpanComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpanComparisons "article.tex" "fnv1a64:b90cfc9a9b98147d" with GapSpanComparisons.vocabulary
