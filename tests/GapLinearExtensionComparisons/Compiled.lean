import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Computing extension groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapLinearExtensionComparisons/article.tex --lean tests/GapLinearExtensionComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLinearExtensionComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLinearExtensionComparisons "article.tex" "fnv1a64:bb7f6c53434ac5eb" with GapLinearExtensionComparisons.vocabulary
