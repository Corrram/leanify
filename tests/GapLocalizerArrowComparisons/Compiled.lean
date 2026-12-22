import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse transport of objects and arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizerArrowComparisons/article.tex --lean tests/GapLocalizerArrowComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizerArrowComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizerArrowComparisons "article.tex" "fnv1a64:d9418921e105f8bc" with GapLocalizerArrowComparisons.vocabulary
