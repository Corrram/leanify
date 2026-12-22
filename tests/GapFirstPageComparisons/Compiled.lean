import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparisons on the first page.
Regenerate the pin with

    lake exe leanify prepare tests/GapFirstPageComparisons/article.tex --lean tests/GapFirstPageComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFirstPageComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFirstPageComparisons "article.tex" "fnv1a64:f6182765a3725268" with GapFirstPageComparisons.vocabulary
