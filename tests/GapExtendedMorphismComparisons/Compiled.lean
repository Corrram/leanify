import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps into an extended complex.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtendedMorphismComparisons/article.tex --lean tests/GapExtendedMorphismComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtendedMorphismComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtendedMorphismComparisons "article.tex" "fnv1a64:a5a9ef06d04a1ba2" with GapExtendedMorphismComparisons.vocabulary
