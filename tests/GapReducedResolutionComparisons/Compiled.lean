import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reduction of resolutions.
Regenerate the pin with

    lake exe leanify prepare tests/GapReducedResolutionComparisons/article.tex --lean tests/GapReducedResolutionComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReducedResolutionComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReducedResolutionComparisons "article.tex" "fnv1a64:68485574da7741c2" with GapReducedResolutionComparisons.vocabulary
