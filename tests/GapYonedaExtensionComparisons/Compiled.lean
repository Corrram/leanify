import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Uniqueness of a cocontinuous extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapYonedaExtensionComparisons/article.tex --lean tests/GapYonedaExtensionComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapYonedaExtensionComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapYonedaExtensionComparisons "article.tex" "fnv1a64:d83c1793cbfd366e" with GapYonedaExtensionComparisons.vocabulary
