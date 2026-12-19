import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the Yoneda correspondences.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentableConeComparisons/article.tex --lean tests/GapRepresentableConeComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentableConeComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentableConeComparisons "article.tex" "fnv1a64:74d6746a81763c60" with GapRepresentableConeComparisons.vocabulary
