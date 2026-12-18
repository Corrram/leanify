import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Printing comparison signs.
Regenerate the pin with

    lake exe leanify prepare tests/GapComparisonSignsData/article.tex --lean tests/GapComparisonSignsData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComparisonSignsData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComparisonSignsData "article.tex" "fnv1a64:682ea9cb42b2da2b" with GapComparisonSignsData.vocabulary
