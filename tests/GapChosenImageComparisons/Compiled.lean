import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparing a factorization with an image.
Regenerate the pin with

    lake exe leanify prepare tests/GapChosenImageComparisons/article.tex --lean tests/GapChosenImageComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChosenImageComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChosenImageComparisons "article.tex" "fnv1a64:788151944e417802" with GapChosenImageComparisons.vocabulary
