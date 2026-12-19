import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Ordered value group inclusions.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderedValueGroupInclusions/article.tex --lean tests/GapOrderedValueGroupInclusions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderedValueGroupInclusions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderedValueGroupInclusions "article.tex" "fnv1a64:c21ff5ee4f071657" with GapOrderedValueGroupInclusions.vocabulary
