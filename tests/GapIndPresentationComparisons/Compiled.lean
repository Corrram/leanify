import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Ind-objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapIndPresentationComparisons/article.tex --lean tests/GapIndPresentationComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIndPresentationComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIndPresentationComparisons "article.tex" "fnv1a64:d31a15c619867187" with GapIndPresentationComparisons.vocabulary
