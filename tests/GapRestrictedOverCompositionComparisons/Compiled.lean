import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The composition comparison for restricted slices.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedOverCompositionComparisons/article.tex --lean tests/GapRestrictedOverCompositionComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedOverCompositionComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedOverCompositionComparisons "article.tex" "fnv1a64:092c0f5d3023bb63" with GapRestrictedOverCompositionComparisons.vocabulary
